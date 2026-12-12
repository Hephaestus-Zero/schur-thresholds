"""Rebuild and replay the exported theorems, or replay a packaged export only.

Run from any directory with the pinned Lean toolchain. The release mode uses
Nanoda as well as Lean's kernel. The replay mode needs no mathlib checkout.
"""

import argparse
import gzip
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

HOME = Path(__file__).resolve().parents[1]
PROOFS = HOME / "proofs"
MODULES = [
    "Basic",
    "Colour",
    "Numbers",
    "Formula",
    "Interval",
    "Lower",
    "Period",
    "Exchange",
    "Consecutive",
    "Translate",
    "Upper",
    "Rigidity",
    "Extremal",
    "Mass",
    "Parabola",
    "Weights",
    "Padded",
    "Overflow",
    "Lift",
    "Early",
    "Far",
    "Mirror",
    "Bridge",
    "Alternation",
    "EvenRun",
    "Restricted",
    "Shifted",
    "Standard",
    "Complete",
    "Tiny",
    "Small",
    "Diagonal",
    "Gaiser",
    "Fast",
    "Lattice",
    "Contact",
    "Radical",
    "Sun",
]
THEOREMS = [
    "exact_formula",
    "compact_formula",
    "extremal_iff",
    "rigid_eight",
    "rigid_twenty",
    "five",
    "six",
    "seven",
    "eight",
    "nine",
    "ten",
    "nineteen",
    "twenty",
    "Repeat.exact_off_diagonal",
    "Repeat.large_diagonal",
    "Repeat.small_diagonal",
    "Repeat.gaiser_6_4",
    "Repeat.polynomial_iff",
    "Repeat.onset_19",
    "Repeat.twenty_nineteen",
    "Repeat.twentyone_nineteen",
    "Repeat.extremal_iff",
    "Repeat.rigid_nineteen",
    "Tiny.rigid_three",
    "Tiny.rigid_four",
    "Repeat.fast_onset",
    "Repeat.onset_million",
    "Repeat.unique_contact",
    "Repeat.joint_optimum",
    "Repeat.radical_onset",
    "Repeat.simple_onset",
    "Repeat.sharp_390",
    "Repeat.onset_79",
    "Repeat.sun_counterexample",
    "Repeat.sun_extremal_iff",
    "Repeat.sun_unique_iff",
    "Repeat.sun_conjecture_12_false",
]
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
EXPORT = HOME / "data" / "weak-schur.ndjson.gz"
RELEASE_SOURCE = "4868f632f684a434846d847d90e37282d8e3375549d81ebba1c48c6794a5ab18"
RELEASE_PROOF = "829a9debfb206adb4942b551700c30ccbf656e57a69b68883cf3c1d84ca071b3"


def check(ok, note):
    if not ok:
        raise RuntimeError(note)


def run(args, **kw):
    return subprocess.run(args, cwd=PROOFS, check=True, **kw)


def stdout(args, **kw):
    return run(
        args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, **kw
    ).stdout.strip()


def sources():
    h = hashlib.sha256()
    paths = sorted(PROOFS.glob("*.lean")) + sorted(
        (PROOFS / "WeakSchur").glob("*.lean")
    )
    check(len(paths) == len(MODULES) + 1, "unexpected source inventory")
    for p in paths:
        text = p.read_text()
        check(
            not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", text), p.name
        )
        h.update(
            p.relative_to(PROOFS).as_posix().encode() + b"\0" + p.read_bytes() + b"\0"
        )
    return h.hexdigest()


def deps(location):
    """Use already compiled dependency directories, never another project's modules."""
    lock = json.loads((PROOFS / "lake-manifest.json").read_text())
    paths = []
    for dep in lock["packages"]:
        root = location / dep["name"]
        if not (root / ".lake/build/lib/lean").is_dir():
            check(dep["name"] == "Cli", f"missing built dependency {root}")
            continue
        if (root / ".git").exists():
            head = stdout(["git", "-C", root, "rev-parse", "HEAD"])
            check(head == dep["rev"], f"unexpected revision for {dep['name']}")
        paths.append(str(root / ".lake/build/lib/lean"))
    return paths


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--deps", type=Path, default=PROOFS / ".lake" / "packages")
    ap.add_argument(
        "--nanoda", action="store_true", help="also check using independent Rust kernel"
    )
    ap.add_argument("--scratch", type=Path, help="temporary directory root")
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument(
        "--replay", action="store_true", help="use packaged kernel proof (no mathlib)"
    )
    mode.add_argument(
        "--save", action="store_true", help="save freshly checked kernel proof"
    )
    args = ap.parse_args()
    check(not args.save or args.nanoda, "--save requires --nanoda")
    version = stdout(["lean", "--version"])
    print(version, flush=True)
    check("version 4.36.0," in version, "expected Lean v4.36.0")
    bindir = Path(stdout(["lean", "--print-prefix"])) / "bin"

    def binpath(name):
        path = bindir / name
        if path.exists():
            return path
        alt = shutil.which(name)
        check(alt, f"missing {name}")
        return alt

    source_digest = sources()
    print("Lean sources SHA256", source_digest, flush=True)
    if args.replay:
        check(
            source_digest == RELEASE_SOURCE,
            "source files differ from the audited release",
        )
    with tempfile.TemporaryDirectory(dir=args.scratch, prefix="weak-schur-") as work:
        d = Path(work).resolve()
        out = d / "theorems.ndjson"
        if args.replay:
            with gzip.open(EXPORT, "rb") as f, out.open("wb") as g:
                shutil.copyfileobj(f, g)
            print("Replaying stored export. This does not rebuild the Lean sources.")
        else:
            (d / "WeakSchur").mkdir()
            env = dict(
                os.environ,
                LEAN_PATH=os.pathsep.join([str(d), *deps(args.deps.resolve())]),
            )
            mods = ["WeakSchur." + m for m in MODULES] + ["WeakSchur"]
            for mod in mods:
                stem = mod.replace(".", "/")
                result = stdout(
                    ["lean", "-j", "3", "-o", d / (stem + ".olean"), stem + ".lean"],
                    env=env,
                )
                print("Compiled", mod, flush=True)
                check("warning:" not in result and "error:" not in result, result)
                if result:
                    print(result, flush=True)
                if mod == "WeakSchur":
                    lists = re.findall(r"depends on axioms: \[([^\]]+)\]", result)
                    check(
                        len(lists) == len(THEOREMS)
                        and all(set(v.split(", ")) == set(AXIOMS) for v in lists),
                        "unexpected axiom report",
                    )
            names = ["WeakSchur." + name for name in THEOREMS]
            with out.open("wb") as f:
                run(
                    [binpath("leanexport"), "WeakSchur", "--", *names],
                    env=env,
                    stdout=f,
                )
        digest = hashlib.sha256(out.read_bytes()).hexdigest()
        print("Export", out.stat().st_size, "bytes SHA256", digest, flush=True)
        if args.replay:
            check(
                digest == RELEASE_PROOF, "proof export differs from the audited release"
            )
        run([binpath("leanchecker"), "--from-export", out])
        print("Lean kernel replay passed", flush=True)
        if args.nanoda:
            with out.open("rb") as f:
                replay = stdout([binpath("nanoda_bin"), "nanoda.json"], stdin=f)
            check(
                re.search(r"Checked [0-9]+ declarations with no errors", replay),
                replay[-1200:],
            )
            for name in THEOREMS:
                check(
                    f"theorem WeakSchur.{name} " in replay, f"{name} missing in export"
                )
            print(replay, flush=True)
        if args.save:
            with (
                EXPORT.open("wb") as g,
                gzip.GzipFile(
                    fileobj=g, mode="wb", filename="", compresslevel=6, mtime=0
                ) as f,
                out.open("rb") as src,
            ):
                shutil.copyfileobj(src, f)
            check(
                hashlib.sha256(gzip.decompress(EXPORT.read_bytes())).hexdigest()
                == digest,
                "invalid compressed export",
            )
            print("Written and round-tripped", EXPORT.name)


if __name__ == "__main__":
    main()
