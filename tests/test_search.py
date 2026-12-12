"""Arithmetic, construction, adaptive and adversarial cross-checks."""

import random
import unittest
from itertools import combinations

from scripts import analyse545 as a
from src import restricted as r
from src import weak_schur as w


def monochromatic_sum(k, m, n, colour, at_least=True):
    """An independent bitset DP over positive multiplicities and support size.

    The only possible sums tested at x use positions strictly smaller than x.
    """
    for d in (0, 1):
        tab = [[0] * (k + 1) for _ in range(k + 1)]
        tab[0][0] = 1
        mask = (1 << (n + 1)) - 1
        for x in range(1, n + 1):
            if colour(x) != d:
                continue
            if any(
                (tab[k][j] >> x) & 1 for j in range(m, k + 1 if at_least else m + 1)
            ):
                return True
            if k == m:
                for i in range(k, 0, -1):
                    tab[i][i] |= (tab[i - 1][i - 1] << x) & mask
                continue
            for i in range(k - 1, -1, -1):
                for j in range(i + 1):
                    v = tab[i][j]
                    if not v:
                        continue
                    for f in range(1, k - i + 1):
                        if f * x > n:
                            break
                        tab[i + f][j + 1] |= (v << (f * x)) & mask
    return False


def hard(m, k, kind, mod=0):
    h = k - m
    n = r.number(k, m)
    B = set()
    if kind == "run":
        B.update(range(m + 1, 2 * m))
    if kind == "alt":
        B.update(range(2, 2 * m, 2))
    if kind == "last":
        B.update(range(1, m - 1))
    R = [x for x in range(1, 2 * m) if x not in B]
    s = R[m - 2]
    a = sum(R[: m - 1]) + h * R[0]
    B.update(a + x for x in R[m - 1 :])

    def tot():
        bs = sorted(B)[:m]
        return bs[-1], sum(bs) + h * bs[0]

    b, t = tot()
    if t + a <= n:
        B.add(t + a)
    if kind == "fast":
        for _ in range(5 if h else 4):
            b, t = tot()
            if b < 8 * m:
                break
            B.add(t + a)
            edge = (s + b - 1) // 2
            B.update(range(edge - m + 1, edge + 1))
        b, t = tot()
        e = b + 2 - b % 2
        if mod == 1:
            B.add(e)
        if mod == 2:
            q = R[: m - 1]
            extra = h * q[0]
            if (sum(q) + extra) % 2 == 0:
                B.add(sum(q) + extra + e)
            else:
                u = next((x for x in q if x % 2 and (not h or x != q[0])), None)
                if u is not None:
                    B.add(sum(q) - u + extra + 2 * e + 2)
                else:
                    B.add(sum(q) + extra + e - q[0] + q[1])
        if mod == 3:
            B.add(e + 2)
        if mod == 4:
            B.update((e, e + 2))
    else:
        if kind == "wide":
            B.update(range(2 * m, 3 * m))
        if kind in ("run", "alt"):
            B.add(2 * m)
        if kind == "last":
            B.update((2 * m, 2 * m + 1))
        b, t = tot()
        B.add(t + a)
        if mod == 1:
            B.add(m * (m + 1) + 2 * h)
        if mod == 2 and kind == "wide":
            B.discard(3 * m - 2)
            B.add(m)
            b, t = tot()
            B.add(t + a)
    return B


class Check(unittest.TestCase):
    def certificate(self, k, m, f):
        queried = {}

        def oracle(i):
            self.assertNotIn(i, queried)
            self.assertTrue(1 <= i <= r.number(k, m))
            queried[i] = int(f(i))
            return queried[i]

        got = r.find(k, m, oracle)
        self.assertTrue(got.check(k, m, f))
        # Recheck using a separate expression and only positions read by the search.
        self.assertEqual(len({x for x, _ in got.terms}), m)
        self.assertEqual(sum(count for _, count in got.terms), k)
        self.assertTrue(all(type(c) == int and c > 0 for _, c in got.terms))
        result = sum(x * count for x, count in got.terms)
        self.assertEqual(got.total, result)
        self.assertTrue(all(queried[x] == queried[result] for x, _ in got.terms))
        self.assertEqual(len(queried), got.queries)
        if k == m:
            self.assertLessEqual(got.queries, (20 if k >= 64 else 110) * k)
        elif m >= 64 or k - m >= 32 * m:
            self.assertLessEqual(got.queries, 32 * m)
        else:
            self.assertLessEqual(got.queries, 90 * m)
        return got

    def test_545(self):
        word = a.read_word()
        # Alternative reduction directly from all triples, with no A+A table.
        h = {i: ({word[i]} if i <= 273 else set(a.COLOURS)) for i in range(1, 546)}
        while True:
            before = sum(map(len, h.values()))
            for x, y, z in a.TRIPLES:
                if z <= 273:
                    continue
                if y <= 273 and word[x] == word[y]:
                    h[z].discard(word[x])
                if y > 273:
                    if h[y] == {word[x]}:
                        h[z].discard(word[x])
                    if h[z] == {word[x]}:
                        h[y].discard(word[x])
            if sum(map(len, h.values())) == before:
                break
        d, e, rounds, initial, _ = a.propagate(word)
        self.assertEqual({i: h[i] for i in a.HIGH}, d)
        self.assertEqual((initial, len(e), rounds[-1]), (4989, 6, (49, 323)))
        poly, _ = a.count(d, e, a.mirror(word))
        self.assertEqual((min(poly), poly[2], poly[3], max(poly)), (2, 1, 47, 50))
        self.assertEqual(sum(poly.values()), a.inclusion_exclusion(d, e))
        self.assertEqual(sum(poly.values()), 333976656936960)

    def test_diagonal(self):
        known = [24, 52, 101, 166, 253, 365, 505, 676, 881, 1123]
        self.assertEqual([r.number(i, i) for i in range(3, 13)], known)
        for k in range(5, 1001):
            old = 1 + (k - 1) * k * (k + 5) // 2
            vals = {
                t: k * (2 * k - 1) + (k - 1 - t) * (k * (k - 1) // 2 + (k - 1) * t)
                for t in range(2, k)
            }
            vals[1] = old
            best = max(vals.values())
            self.assertEqual(w.threshold(k), best)
            self.assertEqual(
                set(w.optima(k)), {i for i, v in vals.items() if v == best}
            )
        self.assertEqual(w.optima(19), (1, 4))
        self.assertEqual(w.optima(20), (4, 5))
        self.assertEqual(w.threshold(20), 4770)

    def test_repeated(self):
        self.assertEqual(
            [r.onset(m) for m in (3, 4, 5, 18, 19, 20, 24, 50, 100, 1000)],
            [3, 4, 6, 19, 21, 22, 27, 58, 118, 1204],
        )
        for m in range(3, 100):
            for k in range(m + 1, 2 * m + 2):
                h = k - m
                # Separate arc expression from the translation, not a vertex test.
                vals = [
                    m * (2 * m - 1)
                    + (m - 1 - t) * (m * (m - 1) // 2 + (m - 1) * t + h * (t + 1))
                    + h * (t + 2)
                    for t in range(1, m)
                ]
                self.assertEqual(max(vals), r.arc(k, m, r.vertex(k, m)))
                self.assertEqual(r.number(k, m), max(r.base(k, m), *vals))
            first = next(
                k for k in range(m, 2 * m + 1) if r.number(k, m) == r.base(k, m)
            )
            self.assertEqual(first, r.onset(m))
            self.assertTrue(
                all(r.base(k, m) == r.number(k, m) for k in range(first, 2 * m + 2))
            )
        for m in [1000, 10**6, 10**20, 10**100]:
            k = r.onset(m)
            self.assertGreater(r.number(k - 1, m), r.base(k - 1, m))
            self.assertEqual(r.number(k, m), r.base(k, m))

    def test_constructions(self):
        for m in range(3, 26):
            n = r.number(m, m)
            for f in (
                [r.extremal(m, m)] if m < 5 else [w.extremal(m, t) for t in w.optima(m)]
            ):
                self.assertFalse(monochromatic_sum(m, m, n - 1, f))
                for last in (0, 1):

                    def extended(x, f=f, n=n, last=last):
                        return f(x) if x < n else last

                    self.assertTrue(monochromatic_sum(m, m, n, extended))
                    for flip in [0, 1]:
                        self.certificate(m, m, lambda x, flip=flip: extended(x) ^ flip)
        for m in range(3, 10):
            for k in range(m + 1, m + 5):
                n = r.number(k, m)
                self.assertFalse(monochromatic_sum(k, m, n - 1, r.extremal(k, m)))
                for c in (0, 1):
                    self.assertTrue(
                        monochromatic_sum(k, m, n, r.extremal(k, m, c), False)
                    )
        self.assertFalse(monochromatic_sum(20, 19, 4180, r.extremal(20, 19)))
        self.assertTrue(monochromatic_sum(20, 19, 4181, r.extremal(20, 19, 0), False))

    def test_lemmas(self):
        checked = 0
        for length in range(2, 19):
            lo = 1 - length // 2
            hi = lo + length - 1
            for count in range((length - 2) // 4 + 1):
                for deleted in combinations(range(lo, hi + 1), count):
                    holes = set(deleted)
                    for m in range(2, length - 4 * count + 1):
                        a = m * (lo + count) + m * (m - 1) // 2
                        b = m * (hi - count) - m * (m - 1) // 2
                        for z in range(a, b + 1):
                            xs = w.dense_sum(m, lo, hi, holes, z)
                            self.assertEqual(
                                (len(xs), len(set(xs)), sum(xs)), (m, m, z)
                            )
                            self.assertTrue(
                                all(lo <= x <= hi and x not in holes for x in xs)
                            )
                            checked += 1
                        if length > 14:
                            continue
                        for j in range(1, m - 2):
                            if (m - 2 - j) * (hi - lo) < (m - 1) * (m - 2 + 2 * count):
                                continue
                            for z in range(
                                a + j * (lo + count), b + j * (hi - count) + 1
                            ):
                                xs, x = r.padded(m, j, lo, hi, holes, z)
                                self.assertEqual(
                                    (len(xs), len(set(xs)), sum(xs) + j * x), (m, m, z)
                                )
                                self.assertIn(x, xs)
                                self.assertTrue(
                                    all(lo <= i <= hi and i not in holes for i in xs)
                                )
        self.assertGreater(checked, 100000)

    def test_random(self):
        gen = random.Random(545)
        for m in [
            3,
            4,
            5,
            7,
            8,
            9,
            11,
            17,
            19,
            20,
            63,
            64,
            79,
            80,
            127,
            128,
            129,
            251,
            1024,
        ]:
            for j in [0, 1, 2, m - 1, 32 * m, 10**8]:
                for density in [0, 0.0125, 0.2, 0.49, 0.8, 0.99, 1]:
                    seen = {}

                    def oracle(x, seen=seen, density=density):
                        if x not in seen:
                            seen[x] = int(gen.random() < density)
                        return seen[x]

                    self.certificate(m + j, m, oracle)
                for d in (0, 1):
                    orig = r.extremal(m + j, m, d)
                    for step in [3, 23, 193]:
                        self.certificate(
                            m + j,
                            m,
                            lambda x, orig=orig, step=step: (
                                orig(x) ^ int(x % step == 0)
                            ),
                        )

    def test_stress(self):
        steps = set()
        for m in [
            3,
            4,
            5,
            6,
            7,
            8,
            12,
            23,
            39,
            60,
            63,
            64,
            65,
            75,
            79,
            80,
            94,
            120,
            127,
            128,
            150,
            256,
            1024,
        ]:
            for j in [0, 1, 2, 3, m, 32 * m, 10**8]:
                for kind in ("run", "alt", "wide", "last", "fast"):
                    for mod in range(5 if kind == "fast" else 3):
                        b = hard(m, m + j, kind, mod)
                        steps.add(self.certificate(m + j, m, b.__contains__).step)
        self.assertTrue(
            {
                "period, first edge",
                "period, second edge",
                "reflection",
                "even tail",
                "bridge from first sum",
                "bridge from second sum",
                "last reflection",
                "reflection centre",
            }
            <= steps
        )

    def test_ending(self):
        for k, m in [
            (8, 8),
            (19, 19),
            (20, 20),
            (20, 19),
            (127, 126),
            (129, 128),
            (1001, 1000),
            (10**12, 8),
        ]:
            for flip in (0, 1):
                for c in (0, 1):
                    f = r.extremal(k, m, c)
                    self.certificate(k, m, lambda x, f=f, flip=flip: f(x) ^ flip)
        a = self.certificate(1000, 1000, w.extremal(1000, 250, 0))
        self.assertEqual((a.queries, a.total), (3750, 563187250))
        s = self.certificate(10**12, 8, r.extremal(10**12, 8, 0))
        self.assertEqual(s.queries, 25)
        for m in [128, 610, 1024]:
            for k in (m, m + 1):
                f = r.extremal(k, m, 0)
                u = r.number(k, m) // k
                self.certificate(
                    k, m, lambda i, u=u, m=m, f=f: 1 if abs(i - u) <= m else f(i)
                )
                self.certificate(k, m, lambda i, u=u, f=f: 1 if i == u else f(i))

    def test_invalid(self):
        for args in [(3, 4), (2, 2), (4, True), (8.2, 5)]:
            with self.assertRaises(ValueError):
                r.number(*args)
        with self.assertRaises(ValueError):
            w.find(12, lambda i: 3)
        with self.assertRaises(ValueError):
            r.find(12, 9, lambda i: -1)
        with self.assertRaises(ValueError):
            w.blocks(20, 1)
        with self.assertRaises(IndexError):
            r.extremal(20, 19)(4181)
        with self.assertRaises(ValueError):
            w.dense_sum(5, 1, 6, {1, 3}, 15)


if __name__ == "__main__":
    unittest.main()
