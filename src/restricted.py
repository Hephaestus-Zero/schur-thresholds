"""Two-colour sums with k positive inputs and exactly m distinct values.

All public calls use (k, m) in Gaiser's order. The threshold is also the
one for at least m distinct inputs. Positions are one-based. 0 and 1 are
colour labels. Witnesses store multiplicities, even for enormous k.
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Callable
from dataclasses import dataclass
from itertools import pairwise
from math import isqrt

from . import weak_schur as distinct


def _check(k: int, m: int):
    if type(k) is not int or type(m) is not int or k < m or m < 3:
        raise ValueError("expected integers k >= m >= 3")


def base(k: int, m: int) -> int:
    """Gaiser's lower bound in Theorem 1.1."""
    _check(k, m)
    return k * k + (m * (m - 1) // 2 + 1) * k + m * (m - 2)


def arc(k: int, m: int, t: int) -> int:
    """Lower bound with a blue prefix of length t >= 1."""
    _check(k, m)
    if type(t) is not int or not 1 <= t < m:
        raise ValueError("expected 1 <= t < m")
    u = m * (m - 1) // 2 + k * (t + 1)
    return (k - m) + t * (t + 1) // 2 + (m - t) * u + (m - t) * (m - t - 1) // 2


def vertex(k: int, m: int) -> int:
    """Nearest integer to the vertex of the concave quadratic, ties up."""
    _check(k, m)
    return max(1, ((m - 1) * (2 * k - m - 2) + 2 * (k - 1)) // (4 * (k - 1)))


def number(k: int, m: int) -> int:
    """Exact first forcing length. Constant number of integer operations."""
    _check(k, m)
    if k == m:
        if k <= 4:
            return base(k, m)
        return distinct.threshold(k)
    return max(base(k, m), arc(k, m, vertex(k, m)))


def onset(m: int) -> int:
    """Least K such that number(k,m) = base(k,m) for every k >= K."""
    _check(m, m)
    if m < 5:
        return m
    # Both forms are proved in WeakSchur/Radical.lean. The universal
    # correction is sufficient for all m. The constant is sharp from 390.
    c = 124 if m >= 390 else 126 * (m + 2) // (m + 17)
    z = isqrt(2 * (m - 3) ** 2 + c)
    return max(m + 1, (z + m - 3) // 2 + 1)


Word = tuple[tuple[int, int, int], ...]


def patterns(k: int, m: int) -> tuple[Word, ...]:
    """All longest avoiding words, one per pair obtained by swapping colours."""
    n = number(k, m)
    if k == m:
        if m >= 5:
            return tuple(distinct.blocks(m, t) for t in distinct.optima(m))
        if m == 4:
            return (
                blocks(4, 4),
                ((1, 1, 0), (2, 2, 1), (3, 12, 0), (13, 43, 1), (44, 51, 0)),
                ((1, 1, 0), (2, 12, 1), (13, 42, 0), (43, 51, 1)),
            )
        return (blocks(3, 3),)
    results = [blocks(k, m)] if n == base(k, m) else []
    v = vertex(k, m)
    for t in (v - 1, v):  # ties are rounded upwards by vertex
        if t >= 1 and arc(k, m, t) == n:
            u = k * (t + 1) + m * (m - 1) // 2
            results.append(((1, t, 1), (t + 1, u - 1, 0), (u, n - 1, 1)))
    return tuple(results)


def blocks(k: int, m: int) -> tuple[tuple[int, int, int], ...]:
    """One avoiding colouring of [1, number(k,m)-1] as inclusive blocks."""
    n = number(k, m)
    if k == m and k >= 5:
        return distinct.blocks(k, distinct.optima(k)[0])
    c = m * (m - 1) // 2
    if n == base(k, m):
        u = k + c
        z = k * u + c
        return ((1, u - 1, 0), (u, z - 1, 1), (z, n - 1, 0))
    t = vertex(k, m)
    u = k * (t + 1) + c
    return ((1, t, 1), (t + 1, u - 1, 0), (u, n - 1, 1))


def extremal(k: int, m: int, last: int | None = None) -> Callable[[int], int]:
    tab, n = blocks(k, m), number(k, m)
    if last not in (None, 0, 1):
        raise ValueError("bad last colour")

    def read(i):
        if last is not None and i == n:
            return last
        for a, b, c in tab:
            if a <= i <= b:
                return c
        raise IndexError(i)

    return read


@dataclass(frozen=True)
class Sum:
    terms: tuple[tuple[int, int], ...]  # sorted (position, multiplicity)
    total: int
    colour: int
    queries: int
    step: str

    def check(self, k: int, m: int, colour: Callable[[int], int]) -> bool:
        return (
            len(self.terms) == len(dict(self.terms)) == m
            and all(1 <= x < self.total and count >= 1 for x, count in self.terms)
            and sum(count for _, count in self.terms) == k
            and sum(x * count for x, count in self.terms) == self.total <= number(k, m)
            and self.colour in (0, 1)
            and self.colour == colour(self.total)
            and all(colour(x) == self.colour for x, _ in self.terms)
        )


def padded(
    m: int, r: int, lo: int, hi: int, holes: set[int], z: int
) -> tuple[list[int], int]:
    """The weighted interval lemma, with the repeated point at one end."""
    h = len(holes)
    if not (
        m >= 3
        and r >= 0
        and hi - lo + 1 >= m + 4 * h
        and (m - 2 - r) * (hi - lo) >= (m - 1) * (m - 2 + 2 * h)
        and (m + r) * (lo + h) + m * (m - 1) // 2
        <= z
        <= (m + r) * (hi - h) - m * (m - 1) // 2
    ):
        raise ValueError("outside the weighted interval lemma")
    if z <= (r + 1) * lo + (m - 1) * (hi - h) - (m - 1) * (m - 2) // 2:
        x = lo
        while x in holes:
            x += 1
        lo = x + 1
    else:
        x = hi
        while x in holes:
            x -= 1
        hi = x - 1
    rest = {i for i in holes if lo <= i <= hi}
    return [x] + distinct.dense_sum(m - 1, lo, hi, rest, z - (r + 1) * x), x


def compact_sum(m: int, r: int, target: int) -> Counter[int]:
    """Realize a positive target with m nearby inputs and r extra copies."""
    if m < 3 or r < 1:
        raise ValueError("expected m >= 3 and r >= 1")
    start, gap = divmod(target - m * (m - 1) // 2, m + r)
    if start < 1:
        raise ValueError("target below the least sum")
    xs = Counter(range(start, start + m))
    if gap > r * (m - 1):
        # Only r=1 and gap=m. Raise the last term by 2 and repeat
        # the penultimate one, thereby increasing the total by m.
        del xs[start + m - 1]
        xs[start + m + 1] = 1
        xs[start + m - 2] += 1
    else:
        offset, rem = divmod(gap, r)
        xs[start + offset] += r - rem
        if rem:
            xs[start + offset + 1] += rem
    return xs


class _Done(Exception):
    pass


def find(k: int, m: int, colour: Callable[[int], int]) -> Sum:
    """Discover a same-colour solution by adaptive colour queries.

    The oracle is assumed to be a fixed two-colouring of [1,number(k,m)].
    The worst-case query cost is O(m), independent of k, and the
    multiplicities are kept in compressed form. See docs/reports/search.md.
    """
    n, r = number(k, m), k - m
    if r == 0 and m >= 5:
        x = distinct.find(k, colour)
        return Sum(
            tuple((v, 1) for v in x.summands), x.total, x.colour, x.queries, x.step
        )
    seen = {}

    def read(x):
        if x < 1 or x > n:
            raise ArithmeticError(f"bad query {x} of {n}")
        if x not in seen:
            c = colour(x)
            if c not in (0, 1):
                raise ValueError("expected a red-blue colouring")
            seen[x] = int(c)
        return seen[x]

    def weigh(xs):
        return sum(x * v for x, v in xs.items())

    def done(xs, step):
        t = weigh(xs)
        w = Sum(tuple(sorted(xs.items())), t, read(t), len(seen), step)
        if not w.check(k, m, read) or len(seen) != w.queries:
            raise ArithmeticError(f"invalid witness at {step}")
        raise _Done(w)

    def support(points, repeat=None, move=None):
        # r-1 extra copies at repeat and one at move, or r all at repeat.
        xs = Counter(points)
        if r:
            xs[repeat] += r - 1
            xs[move if move is not None else repeat] += 1
        return xs

    def put(xs, x):
        return xs + Counter({x: 1})

    def tiny():
        # Only for the two diagonal cases k=m=3,4, where n <= 52.
        for bit in (0, 1):
            dp = [{0: ()}] + [{} for _ in range(m)]
            for x in range(1, n + 1):
                if read(x) != bit:
                    continue
                if x in dp[m]:
                    done(Counter(dp[m][x]), "small diagonal")
                for j in range(m, 0, -1):
                    for s, path in dp[j - 1].items():
                        if s + x <= n:
                            dp[j].setdefault(s + x, path + (x,))

    def work():
        if r == 0:
            tiny()
            raise ArithmeticError("small diagonal")
        prefix = range(1, 2 * m)
        red = int(sum(map(read, prefix)) >= m)
        blue = 1 - red
        reds = [x for x in prefix if read(x) == red]
        p = reds[0]
        anchors = support(reds[: m - 1], p)
        a, s = weigh(anchors), reds[m - 2]
        for x in reds[m - 1 :]:
            if read(x + a) == red:
                done(put(anchors, x), "first translation")

        def light():
            return sorted(i for i, v in seen.items() if v == blue)[:m]

        def get_total(bs):
            xs = support(bs, bs[0])
            t = weigh(xs)
            if read(t) == blue:
                done(xs, "blue sum")
            return t

        def reflect(bs, t, pairs):
            b = bs[-1]
            if read(t + a) == red:
                done(put(anchors, t), "second translation")
            if read(b + a) == blue:
                done(support(bs[:-1] + [b + a], bs[0]), "translated blue")
            for x in pairs:
                y = s + b - x
                if read(x) == read(y) == red:
                    done(support(reds[: m - 2] + [x, y], p), "reflection")

        def central(t):
            z = t // k
            lo, hi = z - 4 * m, z + 4 * m
            holes = {i for i in range(lo, hi + 1) if read(i) == blue}
            if len(holes) < m:
                pts, x = padded(m, r, lo, hi, holes, t)
                done(support(pts, x), "central interval")

        def force_period(big, small, q, base, goal, switch=None):
            # Walk two opposite-colour paths to a common endpoint.
            gap = weigh(big) - weigh(small)
            if gap not in (1, 2) or (goal - base) % gap or read(base) == read(goal):
                raise ArithmeticError("period endpoints")
            if goal + weigh(small) + weigh(q) > n:
                raise ArithmeticError("period out of range")
            lo, hi = base, goal
            # When many copies are available, transfer all the required
            # copies at once. Only O(log m) bisections, even if k is huge.
            stride = gap * (r if switch else 1)
            while hi - lo > stride:
                mid = lo + (hi - lo) // (2 * gap) * gap
                if read(mid) == read(lo):
                    lo = mid
                else:
                    hi = mid
            if switch:
                left, right = switch
                copies = (hi - lo) // gap
                big = small.copy()
                big[left] -= copies
                big[right] += copies
            if lo + weigh(big) != hi + weigh(small):
                raise ArithmeticError("period endpoints failed to coincide")
            for x, ra in [(lo, big), (hi, small)]:
                first, second = (ra, q) if read(x) == red else (q, ra)
                y = x + weigh(first)
                if read(y) == read(x):
                    done(put(first, x), "period, first edge")
                if read(y + weigh(second)) == read(y):
                    done(put(second, y), "period, second edge")
            raise ArithmeticError("commuting translations")

        def flex(bs):
            # Two close red anchors let us change the red total by any
            # multiple of their distance, up to r copies. In the absence of
            # adjacent reds, the entire prefix must alternate.
            left = next((x for x, y in pairwise(reds) if y == x + 1), None)
            if left is not None:
                right = left + 1
                points = [left, right] + [x for x in reds if x not in (left, right)][
                    : m - 3
                ]
                small = support(points, left)
                q = support(bs[:-1], bs[0])
                e = get_total(bs)
                chosen = put(small, e)
            else:
                left, right = 1, 3
                small = anchors
                q = support(range(2, 2 * m, 2), 2)
                e = 2 * m
                chosen = put(small if read(e) == red else q, e)
                if weigh(chosen) % 2:
                    del chosen[2 * m - 3]
                    chosen[e + 2] = 1
            if e + 2 in chosen and read(e + 2) != read(e):
                goal = e + 2
            elif read(weigh(chosen)) != read(e):
                goal = weigh(chosen)
            else:
                done(chosen, "many copies")
            big = small.copy()
            big[left] -= 1
            big[right] += 1
            force_period(big, small, q, e, goal, (left, right))

        def short(bs):
            b = bs[-1]
            if b == 3 * m - 1:
                if read(b - 1) == red:
                    done(support(reds[: m - 1] + [b - 1], p, 2), "last reflection")
                done(support(reds[: m - 2] + [m, 2 * m - 1], p, m), "reflection centre")
            if b > 3 * m - 2:
                raise ArithmeticError("too many reflected pairs")
            for i in range(1, b - 1):
                if read(i) == read(i + 2):
                    continue
                x = i + 1
                z, y = (i, i + 2) if read(i) == read(x) else (i + 2, i)
                # x and z agree, y differs, 2x-z=y.
                same = [
                    v for v in range(1, b + 1) if read(v) == read(x) and v not in (x, z)
                ]
                other = [v for v in range(1, b + 1) if read(v) == read(y) and v != y]
                S = sorted([x, z] + same[: m - 2])
                B = sorted([y] + other[: m - 1])
                u = next(v for v in S if v != x)
                v = next(v for v in B if v != y and v > 1)
                first, second = support(S, u, x), support(B, v)
                Z, Y = weigh(first), weigh(second)
                if read(Z) == read(x):
                    done(first, "bridge, first sum")
                if read(Y) == read(y):
                    done(second, "bridge, second sum")
                end = put(support([w for w in B if w != y], v), Z)
                if read(weigh(end)) == read(y):
                    done(end, "bridge from first sum")
                done(
                    put(support([w for w in S if w != x], u, z), Y),
                    "bridge from second sum",
                )
            # An alternating prefix starts red at 1.
            q = support(range(2, 2 * m, 2), 2)
            evens = put(q, 2 * m)
            if read(weigh(evens)) == blue:
                done(evens, "alternating evens")
            force_period(
                support(range(1, 2 * m - 1, 2), 1, 3),
                support(range(1, 2 * m - 1, 2), 1),
                q,
                2 * m,
                weigh(evens),
            )

        bs = light()
        t = get_total(bs)
        if t + a <= n:
            reflect(bs, t, range(0))
        fast = m >= 64 or r >= 32 * m
        if t + a > n:
            points = compact_sum(m, r, t)
            if all(read(x) == red for x in points):
                done(points, "balanced sum")
            if fast:
                central(t)
                bs = light()
        if t + a <= n or fast:
            for _ in range(5 if fast else 10):
                b = bs[-1]
                if b < 8 * m:
                    break
                t = get_total(bs)
                top = (s + b - 1) // 2
                reflect(bs, t, range(top - m + 1, top + 1))
                bs = light()
        if fast:
            flex(bs)
            raise ArithmeticError("variable shifts")

        # In the bounded cases either b < 8m or overflow already implied
        # r < t < m/2, making this last scan short as well.
        for x in range(2 * m, bs[-1]):
            read(x)
        bs = light()
        b = bs[-1]
        t = get_total(bs)
        if t + a > n:
            holes = {i for i in bs[:-1] if i >= 2 * m}
            points, x = padded(m, r, 2 * m, b - 1, holes, t)
            done(support(points, x), "interval")
        reflect(bs, t, range(s + 1, (s + b + 1) // 2))
        short(bs)
        raise ArithmeticError("short case")

    try:
        work()
    except _Done as result:
        return result.args[0]
    raise ArithmeticError("no monochromatic configuration")
