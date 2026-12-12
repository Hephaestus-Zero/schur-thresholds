# Exact two-colour Schur numbers with prescribed support

**[Onur Eşer](https://orcid.org/0009-0006-1294-8677)** · Bandırma Onyedi Eylül University · 12 December 2026 · Preprint v1, not peer reviewed

[Main paper](docs/paper.pdf) · [Algorithm note](docs/queries.pdf) · [Interactive calculator](https://hephaestus-zero.github.io/schur-thresholds/) · [Türkçe](https://hephaestus-zero.github.io/schur-thresholds/tr/) · [Release](https://github.com/Hephaestus-Zero/schur-thresholds/releases/tag/v1) · [BibTeX](docs/citation.bib)

How far can one colour the positive integers red and blue without a monochromatic sum of **k** terms using **m** distinct summands? We give the first forcing length and classify every longest avoiding colouring for all **k ≥ m ≥ 3**. Asking for at least m distinct summands gives the same answers. The sum itself is larger than every input and is excluded from m.

## Results and prior work

* Theorem 1 gives the exact threshold. For k > m the maximum of Gaiser's standard construction and Sun's shifted constructions suffices. The diagonal also uses the bound of [Ahmed, Boza, Revuelta and Sanz](https://doi.org/10.1007/s11139-023-00760-y).
* Theorem 2 answers [Gaiser's Open Question 6.4](https://arxiv.org/pdf/2608.08789v1#page=12) with a single integer square root. In particular K(1,000,000) = 1,207,104. Section 9 explains the indexing of the relaxed condition.
* Theorem 3 classifies the extremal colourings. For k ≥ max{m + 1, K(m)}, the only exception to [Sun's Conjecture 12](https://github.com/PYCSON/restricted-schur-proofs/blob/v1.3.0/paper/restricted-schur-v1.3.tex#L277-L279) is **(92, 79)**. Two inequivalent colourings survive through 298,090. Neither survives the next point.
* [Puyi Sun, v1.3](https://doi.org/10.5281/zenodo.24050500) already reported 365, 505 and 676 on the diagonal, the lower bound 4,770 at k = m = 20, and values and asymptotics for the onset. The general theorem proves the matching upper bound 4,770 and gives two extremal colourings there, up to exchange of colours.

The [companion note](docs/queries.pdf) studies how to **find** a sum at the threshold. Its deterministic worst-case bounds are 2m + 1 to 110m distinct colour queries, uniformly in k. Arithmetic and bit costs are separate. The [six-colour supplement](notes/prefix.md) counts completions of one fixed prefix of the [original 545 word](https://github.com/Hephaestus-Zero/schur-545/releases/tag/v1) and gives a local obstruction at 546.

## Run the examples

Use Python 3.11 or later with the standard library. The command-line illustrations print Turkish labels. The arguments are k and m, with m defaulting to k. Node.js is used by the lab tests.

```sh
sha256sum --check --quiet SHA256SUMS
python3 -B scripts/demo.py 92 79 --formula
python3 -B scripts/demo.py 20 19 --last red
python3 -B scripts/demo.py 1000000000000 8 --last red
python3 -B scripts/check_onset.py
python3 -B scripts/analyse545.py
python3 -B -m unittest discover -s tests -v
```

The [finite check](scripts/check_onset.py) evaluates every candidate shift at the critical rows of equation (9), independently of the [search implementation](src/restricted.py). See the [925-row check](audit/onset.txt), [prefix count](audit/prefix.txt) and [test log](audit/suite.txt).

## Check the formal proofs

Start with [the public statements](proofs/WeakSchur.lean), [the definition with multiplicities](proofs/WeakSchur/Mass.lean), [the radical](proofs/WeakSchur/Radical.lean) and [the uniqueness exception](proofs/WeakSchur/Sun.lean). In the repeated-input development, `strict = true` means exactly m, `false` means at least m, `K m` denotes the binomial coefficient H and `onset m` denotes K(m).

Version 1 includes **37 selected theorem statements** and their dependencies. The [build](audit/lean.txt) and [replay](audit/verified.txt) use Lean 4.36.0 and the separate Rust kernel Nanoda, which checked 7,844 declarations. The three permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. These checks concern the encoded discrete statements. The real limits, query complexity and six-colour supplement have separate arguments.

To replay the included export, use Lean 4.36.0 with `leanchecker` and `nanoda_bin` available in the Lean toolchain bin directory or on PATH. Omit `--nanoda` for Lean only. The replay checks the digests and the exported declarations without rebuilding from Mathlib.

```sh
python3 -B scripts/verify_lean.py --replay --nanoda
```

To rebuild from the Lean files, use the pinned [Lake manifest](proofs/lake-manifest.json) and `leanexport` in addition to the replay tools. The script compiles the modules in a temporary directory and prints the SHA-256 digest of the uncompressed export. Compare it to [the release log](audit/verified.txt).

```sh
(cd proofs && lake exe cache get)
python3 -B scripts/verify_lean.py --nanoda
```

The [LaTeX sources](paper/) share one style file. Build in that directory with `tectonic main.tex` and `tectonic queries.tex`. The website works as static files under [docs](docs/).

## Methodology

Onur Eşer directed this investigation following his six-colour construction. OpenAI Codex contributed substantially to the mathematical discoveries, proofs, software, Lean formalization, verification, literature search and writing. The preprint describes this work on page 1 and the scope of the formal development in Section 12. The package makes the mathematical arguments and proof objects available for independent review.
