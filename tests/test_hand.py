"""Finite arithmetic checks for the short Turkish proof, independent of src."""

import unittest
from collections import Counter
from itertools import combinations, pairwise


class HandProof(unittest.TestCase):
    def test_all_majority_prefixes(self):
        prefix = set(range(1, 16))
        cases = Counter()
        exceptions = Counter()
        for t in range(8):
            for blue in combinations(range(1, 16), t):
                red = sorted(prefix.difference(blue))
                a, s = sum(red[:7]), red[6]
                u = s - 7
                candidates = (*blue, *(a + x for x in red[7:]))
                total = sum(candidates)
                self.assertEqual(len(set(candidates)), 8)
                self.assertTrue(all(15 < a + x <= 364 for x in red[7:]))
                self.assertEqual(total, 120 + (7 - t) * a)
                self.assertLessEqual(total, 330)
                self.assertLessEqual(total + a, 372 - 7 * (t - 2) ** 2)
                # The first eight reds always yield two close shifts. Even
                # the largest possible blue-anchor sum leaves space for both.
                sums = sorted(sum(red[:8]) - x for x in red[:8])
                self.assertTrue(any(y - x in (1, 2) for x, y in pairwise(sums)))
                self.assertLessEqual(sums[-1] + 7 * (23 - u) - 28, 175)
                cases[t] += 1
                if total + a < 365:
                    continue
                exceptions[blue] += 1
                if t == 1:
                    self.assertEqual((blue, a, total), ((1,), 35, 330))
                    self.assertEqual(candidates, (1, *range(44, 51)))
                else:
                    self.assertIn(t, (2, 3))
                    self.assertGreaterEqual(365 - a, 316)
                    largest_at_55 = sum(blue) + sum(range(56 - (8 - t), 56))
                    self.assertLess(largest_at_55 + a, 365)
        self.assertEqual(sum(cases.values()), 2**14)
        self.assertEqual(set(exceptions), {(1,), (1, 2), (1, 3), (1, 2, 3)})

    def test_four_pairs(self):
        for total in range(316, 331):
            q, r = divmod(total, 4)
            targets = [q + int(j < r) for j in range(4)]
            self.assertEqual(sum(targets), total)
            for j, z in enumerate(targets):
                pairs = [
                    (x, y) for x, y in combinations(range(16, 56), 2) if x + y == z
                ]
                self.assertGreaterEqual(len(pairs), 14)
                self.assertEqual(len({x for p in pairs for x in p}), 2 * len(pairs))
                self.assertGreaterEqual(len(pairs) - 5 - 2 * j, 3)

    def test_one_surviving_prefix(self):
        def blue(i):
            return i == 1 or 44 <= i <= 329

        for z in range(44, 317):
            q, r = divmod(z - 44, 8)
            terms = {i + q + int(i >= 10 - r) for i in range(2, 10)}
            self.assertEqual(len(terms), 8)
            self.assertTrue(all(2 <= x <= 43 for x in terms))
            self.assertEqual(sum(terms), z)
            self.assertTrue(blue(z))
        for last in range(50, 85):
            z = 1 + sum(range(44, 50)) + last
            self.assertTrue(330 <= z <= 364 and not blue(z))
        for x in range(317, 330):
            self.assertTrue(330 <= x + 35 <= 364)
        for colour, terms in [
            (False, [*range(2, 9), 330]),
            (True, [1, *range(44, 50), 85]),
        ]:
            self.assertEqual(sum(terms), 365)
            self.assertEqual(len(set(terms)), 8)
            self.assertTrue(all(blue(x) == colour for x in terms))


if __name__ == "__main__":
    unittest.main()
