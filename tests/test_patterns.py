"""Independent enumeration of small extremizers and integer-onset checks."""

import unittest
from collections import Counter
from math import isqrt

from src import restricted as r


def enumerate_words(k, m, n):
    # Dynamic program for all feasible sums with j distinct terms and t
    # copies beyond the first, updated incrementally along a binary tree.
    extra = k - m
    mask = (1 << (n + 1)) - 1
    empty = [[0] * (extra + 1) for _ in range(m + 1)]
    empty[0][0] = 1

    def visit(word, a, b):
        x = len(word) + 1
        if x > n:
            yield word
            return
        for bit in range(2 if word else 1):
            old = b if bit else a
            if old[m][extra] & (1 << x):
                continue
            updated = [row.copy() for row in old]
            for j in range(1, m + 1):
                for t in range(extra + 1):
                    for i in range(t + 1):
                        updated[j][t] |= mask & (old[j - 1][t - i] << ((1 + i) * x))
            yield from visit(
                word + str(bit), a if bit else updated, updated if bit else b
            )

    return set(visit("", empty, empty))


def word(pieces):
    flip = pieces[0][2]
    return "".join(str(d ^ flip) * (b - a + 1) for a, b, d in pieces)


class Classify(unittest.TestCase):
    def test_complete_small_cases(self):
        for k, m in [(3, 3), (4, 4), (4, 3), (5, 3), (5, 4)]:
            n = r.number(k, m)
            words = enumerate_words(k, m, n - 1)
            self.assertEqual(words, {word(p) for p in r.patterns(k, m)})
            self.assertFalse(enumerate_words(k, m, n))

    def test_ties(self):
        self.assertEqual(
            [
                len(r.patterns(k, m))
                for k, m in [
                    (3, 3),
                    (4, 4),
                    (8, 8),
                    (19, 19),
                    (20, 20),
                    (20, 19),
                    (21, 19),
                    (92, 79),
                ]
            ],
            [1, 3, 1, 2, 2, 2, 1, 2],
        )
        self.assertEqual(r.onset(79), 92)
        self.assertEqual(r.number(92, 79), 298091)
        for k, m in [(20, 19), (20, 20), (21, 19), (92, 79), (73, 64), (1000, 1000)]:
            for row in r.patterns(k, m):
                for last in (0, 1):
                    n = r.number(k, m)

                    def read(i, n=n, last=last, row=row):
                        if i == n:
                            return last
                        return next(c for lo, hi, c in row if lo <= i <= hi)

                    hit = r.find(k, m, read)
                    self.assertEqual(hit.total, n)
                    self.assertTrue(hit.check(k, m, read))
                    if k == 20 and m == 19 and row[0][1] == 5 and last == 0:
                        self.assertEqual(hit.queries, 71)
                        self.assertEqual(
                            dict(hit.terms), Counter([*range(200, 219), 210])
                        )

    def test_one_comparison(self):
        self.assertEqual(r.onset(10**6), 1207104)
        for m in [*range(5, 5001), 10**12, 10**100, 10**2048]:
            k = r.onset(m)
            self.assertGreaterEqual(k, m + 1)
            self.assertLess(r.base(k - 1, m), r.number(k - 1, m))
            self.assertEqual(r.base(k, m), r.number(k, m))
        # Invert the family of quadratics independently, without the vertex.
        for m in range(5, 391):

            def exact_root(t, m=m):
                a = (m - 1) * (t * (m - 2 - 2 * t) - m)
                b = (m - t) ** 2 + t * t + m + 2 * t
                d = b * b + 8 * max(0, a)
                return (isqrt(d - 1) - b) // 4 + 1

            true = m + max(1, max(exact_root(t) for t in range(1, m)))
            self.assertEqual(r.onset(m), true)

    def test_radical_and_joint_maximum(self):
        ties = []
        last_error = 0
        for m in [*range(5, 100001), 10**18, 10**128, 10**2048]:
            x = m - 3
            # Cross-check both root formulas against the earlier test
            # that compares the actual heights at one candidate.
            cand = max(m + 1, 1 + (x + isqrt(2 * x * x)) // 2)
            k = cand + int(r.number(cand, m) != r.base(cand, m))
            self.assertEqual(k, r.onset(m))
            z = isqrt(2 * x * x + 126 * (m + 2) // (m + 17))
            self.assertEqual(max(m + 1, 1 + (x + z) // 2), k)
            if 1 + (x + isqrt(2 * x * x + 124)) // 2 != k:
                last_error = m
            if r.base(k, m) == r.arc(k, m, r.vertex(k, m)):
                ties.append((k, m, r.vertex(k, m), r.number(k, m)))
        self.assertEqual(last_error, 389)
        self.assertEqual(ties, [(92, 79, 22, 298091)])

    def test_query_trace(self):
        seen = []

        def trace(i):
            seen.append(i)
            return int(1 <= i <= 250 or 750500 <= i <= 563187249)

        result = r.find(1000, 1000, trace)
        self.assertEqual(sum(range(251, 1250)), 749250)
        self.assertEqual(seen[:1999], list(range(1, 2000)))
        self.assertEqual(seen[1999:2749], list(range(750500, 751250)))
        self.assertEqual(seen[2749], 563187250)
        self.assertEqual(seen[2750:], [i for i in range(562687, 563688) if i != 562937])
        self.assertEqual(result.queries, 3750)
        for k, m, t, count in [
            (8, 8, 1, 24),
            (20, 20, 4, 76),
            (20, 19, 5, 71),
            (10**12, 8, None, 25),
        ]:
            if t is None:
                reader = r.extremal(k, m, 0)
            else:
                blocks = next(p for p in r.patterns(k, m) if p[0][1] == t)

                def reader(i, blocks=blocks):
                    return next((c for lo, hi, c in blocks if lo <= i <= hi), 0)

            cert = r.find(k, m, reader)
            self.assertTrue(cert.check(k, m, reader))
            self.assertEqual(cert.queries, count)
            if k == 10**12:
                self.assertEqual(
                    dict(cert.terms),
                    {1: k - 7, **dict.fromkeys(range(2, 8), 1), k * (k + 28) + 28: 1},
                )

    def test_compact(self):
        for m in range(3, 40):
            for h in range(1, 25):
                for start in [1, 315]:
                    for d in range(m + h):
                        total = (m + h) * start + m * (m - 1) // 2 + d
                        xs = r.compact_sum(m, h, total)
                        self.assertEqual(len(xs), m)
                        self.assertEqual(sum(xs.values()), m + h)
                        self.assertEqual(sum(x * v for x, v in xs.items()), total)
                        self.assertGreaterEqual(min(xs), 1)
                        self.assertLessEqual(max(xs) - min(xs), m + 1)


if __name__ == "__main__":
    unittest.main()
