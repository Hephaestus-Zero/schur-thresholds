"""Exact two-colour weak Schur numbers, extremizers and an adaptive search.

Coordinates are 1-based. The parameter k counts distinct summands.
The search accepts a function on [1, threshold(k)] returning 0 or 1.
Uses a finite dynamic program at k = 5, 6, 7 and adaptive queries from k = 8.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass


def _check_k(k: int) -> None:
    if type(k) is not int or k < 5:
        raise ValueError("k must be an integer at least 5")


def previous(k: int) -> int:
    """The lower bound of Ahmed, Boza, Revuelta and Sanz."""
    _check_k(k)
    return 1 + (k - 1) * k * (k + 5) // 2


def threshold(k: int) -> int:
    """The least N forcing k distinct integers and their sum in one colour."""
    _check_k(k)
    return 1 + (k - 1) * (k * (k + 5) + max(0, (k - 10) ** 2 // 8 - 10)) // 2


def cut(k: int, t: int) -> int:
    return k * (k + 1) // 2 + k * t


def block_bound(k: int, t: int) -> int:
    u = cut(k, t)
    return t * (t + 1) // 2 + (k - t) * u + (k - t) * (k - t - 1) // 2


def optima(k: int) -> tuple[int, ...]:
    """t=1 denotes the four-block word. All other t give three blocks."""
    _check_k(k)
    return ((1,) if k <= 19 else ()) + (
        tuple(range((k - 1) // 4, k // 4 + 1)) if k >= 19 else ()
    )


def blocks(k: int, t: int) -> tuple[tuple[int, int, int], ...]:
    """All endpoints are included. 0 = red and 1 = blue."""
    if t not in optima(k):
        raise ValueError(f"choose t in {optima(k)}")
    u, f = cut(k, t), block_bound(k, t)
    result = ((1, t, 1), (t + 1, u - 1, 0), (u, f - 1, 1))
    return result + (((f, threshold(k) - 1, 0),) if t == 1 else ())


def extremal(k: int, t: int, last: int | None = None) -> Callable[[int], int]:
    """An extremizer, optionally extended by one arbitrary colour."""
    pieces, n = blocks(k, t), threshold(k)
    if last not in (None, 0, 1):
        raise ValueError("last must be 0, 1 or None")

    def colour(x: int) -> int:
        if x == n and last is not None:
            return last
        for lo, hi, c in pieces:
            if lo <= x <= hi:
                return c
        raise IndexError(x)

    return colour


@dataclass(frozen=True)
class Witness:
    summands: tuple[int, ...]
    total: int
    colour: int
    queries: int
    step: str

    def check(self, k: int, colour: Callable[[int], int]) -> bool:
        xs = self.summands
        return (
            len(xs) == len(set(xs)) == k
            and min(xs) >= 1
            and sum(xs) == self.total <= threshold(k)
            and self.colour in (0, 1)
            and all(colour(i) == self.colour for i in (*xs, self.total))
        )


def dense_sum(k: int, low: int, high: int, holes: set[int], z: int) -> list[int]:
    """Construct k distinct survivors with sum z using the interval lemma.

    Requires holes within [low,high], length at least k+4h, and z within
    the central range. Each discarded hole is visited at most once.
    """
    h = len(holes)
    if (
        k < 2
        or high - low + 1 < k + 4 * h
        or not all(low <= i <= high for i in holes)
        or not k * (low + h) + k * (k - 1) // 2
        <= z
        <= k * (high - h) - k * (k - 1) // 2
    ):
        raise ValueError("target outside the hypotheses of the interval lemma")
    result = []
    while k > 2:
        j = k - 1
        if z <= low + j * (high - h) - j * (j - 1) // 2:
            while low in holes:
                low += 1
                h -= 1
            x = low
            low += 1
        else:
            while high in holes:
                high -= 1
                h -= 1
            x = high
            high -= 1
        result.append(x)
        z -= x
        k = j
    first = max(low, z - high)
    for x in range(first, first + h + 1):
        if x not in holes and z - x not in holes:
            return result + [x, z - x]
    raise ArithmeticError("reflection should have produced a surviving pair")


class _Done(Exception):
    def __init__(self, result: Witness):
        self.result = result


def find(k: int, colour: Callable[[int], int]) -> Witness:
    """Return a forbidden configuration via O(k) adaptive colour queries.

    For k >= 64 the bound is 20*k. The small-k fallback uses at most
    110*k queries. See docs/reports/search.md for a proof of these bounds.
    """
    n = threshold(k)
    seen: dict[int, int] = {}

    def read(x: int) -> int:
        if not 1 <= x <= n:
            raise ArithmeticError(f"query {x} outside [1,{n}]")
        if x not in seen:
            bit = colour(x)
            if bit not in (0, 1):
                raise ValueError(f"colour at {x} must be 0 or 1")
            seen[x] = int(bit)
        return seen[x]

    def finish(xs: list[int], step: str) -> None:
        terms = tuple(sorted(xs))
        total = sum(terms)
        result = Witness(terms, total, read(total), len(seen), step)
        if not result.check(k, read) or len(seen) != result.queries:
            raise ArithmeticError(f"invalid witness at {step}")
        raise _Done(result)

    def work() -> None:
        if k < 8:
            for bit in (0, 1):
                dp = [{0: ()}] + [{} for _ in range(k)]
                for x in range(1, n + 1):
                    if read(x) != bit:
                        continue
                    if x in dp[k]:
                        finish(list(dp[k][x]), "small diagonal")
                    for j in range(k, 0, -1):
                        for z, path in dp[j - 1].items():
                            if z + x <= n:
                                dp[j].setdefault(z + x, path + (x,))
            raise ArithmeticError("small diagonal")
        prefix = range(1, 2 * k)
        red = int(sum(map(read, prefix)) >= k)
        blue = 1 - red
        reds = [x for x in prefix if read(x) == red]
        anchors = reds[: k - 1]
        a, s = sum(anchors), anchors[-1]
        for x in reds[k - 1 :]:
            if read(x + a) == red:
                finish(anchors + [x], "first translation")

        def light() -> list[int]:
            return sorted(i for i, bit in seen.items() if bit == blue)[:k]

        def blue_sum(bs: list[int]) -> int:
            z = sum(bs)
            if read(z) == blue:
                finish(bs, "blue sum")
            return z

        def central(total: int) -> None:
            # The most compact k-set with this sum has at most one skipped place.
            start, r = divmod(total - k * (k - 1) // 2, k)
            compact = [start + i + (i >= k - r) for i in range(k)]
            if start >= 1 and all(read(i) == red for i in compact):
                finish(compact, "balanced sum")
            mid = total // k
            lo, hi = mid - 3 * k, mid + 3 * k
            if 1 <= lo and hi <= n:
                holes = {y for y in range(lo, hi + 1) if read(y) == blue}
                if len(holes) < k:
                    finish(dense_sum(k, lo, hi, holes, total), "central interval")

        def reflect(bs: list[int], total: int, left: range) -> None:
            b = bs[-1]
            if read(total + a) == red:
                finish(anchors + [total], "second translation")
            if read(b + a) == blue:
                finish(bs[:-1] + [b + a], "translated blue")
            for x in left:
                y = s + b - x
                if read(x) == red and read(y) == red:
                    finish(anchors[:-1] + [x, y], "reflection")

        bs = light()
        if k < 64:
            # Cheap certificates often settle the instance immediately.
            total = blue_sum(bs)
            if total + a <= n:
                reflect(bs, total, range(0))
            else:
                central(total)
            # The bounded-k fallback scans only through the last translated value.
            for y in range(2 * k, bs[-1]):
                read(y)
            bs = light()
            b = bs[-1]
            total = blue_sum(bs)
            if total + a > n:
                holes = {y for y in bs[:-1] if y >= 2 * k}
                finish(dense_sum(k, 2 * k, b - 1, holes, total), "interval")
            reflect(bs, total, range(s + 1, (s + b + 1) // 2))
        else:
            total = blue_sum(bs)
            if total + a > n:
                central(total)
                bs = light()
            # Four reflections suffice even if no red pair is found.
            for _ in range(4):
                b = bs[-1]
                if b < 8 * k:
                    break
                total = blue_sum(bs)
                if total + a > n:
                    raise ArithmeticError("blue reduction failed")
                top = (s + b - 1) // 2
                reflect(bs, total, range(top - k + 1, top + 1))
                bs = light()
        b = bs[-1]
        q = bs[:-1]
        near = next(i for i in range(k - 1) if reds[i + 1] - reds[i] <= 2)
        delta = reds[near + 1] - reds[near]
        big = reds[:near] + reds[near + 1 : k]
        small = reds[: near + 1] + reds[near + 2 : k]
        p = sum(big) + sum(q)
        e = b + 2 - b % 2
        chosen = list(anchors if read(e) == red else q)
        if sum(chosen) % 2:
            chosen.remove(next(x for x in chosen if x % 2))
        chosen += [e] if len(chosen) == k - 1 else [e, e + 2]
        if read(chosen[-1]) != read(e):
            target = chosen[-1]
        elif read(sum(chosen)) != read(e):
            target = sum(chosen)
        else:
            finish(chosen, "even tail")
        if target + p > n:
            raise ArithmeticError("period does not fit")
        # Oppositely coloured endpoints. Bisection needs no monotonicity.
        lo, hi = e, target
        while hi - lo > delta:
            mid = lo + ((hi - lo) // (2 * delta)) * delta
            if read(mid) == read(lo):
                lo = mid
            else:
                hi = mid
        for x, r in ((lo, big), (hi, small)):
            first, second = (r, q) if read(x) == red else (q, r)
            y = x + sum(first)
            if read(y) == read(x):
                finish(first + [x], "period, first edge")
            if read(y + sum(second)) == read(y):
                finish(second + [y], "period, second edge")
        raise ArithmeticError("two different colours at the common endpoint")

    try:
        work()
    except _Done as done:
        return done.result
    raise ArithmeticError("no witness")
