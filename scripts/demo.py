"""İki renkte k terim ve m farklı değer için eşik, son boyamalar ve tanık."""

from __future__ import annotations

import argparse
import sys
from itertools import groupby
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src import restricted as r


def compact(terms):
    """Compress consecutive terms without expanding any multiplicity."""
    parts = []
    for _, group in groupby(enumerate(terms), lambda p: (p[1][0] - p[0], p[1][1])):
        seq = [pair for _, pair in group]
        lo, copies = seq[0]
        hi = seq[-1][0]
        if hi - lo < 3:
            parts.extend(str(x) if n == 1 else f"{n}×{x}" for x, n in seq)
        else:
            span = f"{lo} + ⋯ + {hi}"
            parts.append(span if copies == 1 else f"{copies}×({span})")
    return " + ".join(parts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, help="toplam terim sayısı")
    parser.add_argument(
        "m", type=int, nargs="?", help="farklı toplanan sayısı, varsayılan k"
    )
    parser.add_argument(
        "--last",
        choices=["red", "blue", "both"],
        default="both",
        help="son konumun rengi",
    )
    parser.add_argument(
        "--formula", action="store_true", help="yalnızca sayıları hesapla"
    )
    args = parser.parse_args()
    k = args.k
    m = k if args.m is None else args.m
    if not k >= m >= 3:
        parser.error("k ≥ m ≥ 3 olmalı")
    n = r.number(k, m)
    print(f"k = {k}   m = {m}   N = {n}   K({m}) = {r.onset(m)}")
    print(f"Son kaçınan uzunluk {n - 1}. G = {r.base(k, m)}.")
    if args.formula:
        return
    names = ("Kırmızı", "Mavi")
    for idx, pieces in enumerate(r.patterns(k, m), start=1):
        print(f"\n{idx}. boyama")
        for lo, hi, bit in pieces:
            print(f"  {names[bit]:8} {lo}" + (f"–{hi}" if lo != hi else ""))
        for last in [0, 1] if args.last == "both" else [int(args.last == "blue")]:

            def colour(i, pieces=pieces, last=last):
                if i == n:
                    return last
                for low, high, bit in pieces:
                    if low <= i <= high:
                        return bit
                raise IndexError(i)

            result = r.find(k, m, colour)
            if (
                result.total != n
                or result.colour != last
                or not result.check(k, m, colour)
            ):
                raise ArithmeticError("geçersiz tanık")
            print(f"  {names[last]} son nokta · {result.queries} sorgu")
            print(f"    {compact(result.terms)} = {n}")


if __name__ == "__main__":
    main()
