"""Independent certificate for the finite range of equation (9) in the paper.

Use every shifted construction rather than rounding to a nearest vertex.
Uses only integer arithmetic and does not import the formula implementation.
"""

from math import isqrt


def check(ok, *details):
    if not ok:
        raise AssertionError(details)


def row(m, r):
    k = m + r
    H = m * (m - 1) // 2
    standard = k * k + (H + 1) * k + m * (m - 2)
    gaps = []
    for t in range(1, m):
        u = H + k * (t + 1)
        shifted = r + t * (t + 1) // 2 + (m - t) * u + (m - t) * (m - t - 1) // 2
        gaps.append(shifted - standard)
    best = max(gaps)
    return best, [i for i, gap in enumerate(gaps, 1) if gap == best]


def norm(m, r):
    return (m + 2 * r + 3) ** 2 - 2 * (m - 3) ** 2


def radical(m, c):
    x = m - 3
    return max(m + 1, 1 + (x + isqrt(2 * x * x + c)) // 2)


def main():
    contacts = []
    for m in range(3, 928):
        c = 126 * (m + 2) // (m + 17)
        h = max(1, 1 + (207 * m - 3600) // 1000)
        h += int(norm(m, h) <= c)
        gap, optimizers = row(m, h)
        check(gap <= 0 and norm(m, h) > c, "right", m, h, gap)
        if gap == 0:
            contacts.append((m + h, m, optimizers))
        if h > 1:
            before, _ = row(m, h - 1)
            check(before > 0 and norm(m, h - 1) <= c, "left", m, h, before)
        if m >= 5:
            check(m + h == radical(m, c), "radical", m)
        if m >= 390:
            check(norm(m, h) > 124 and (h == 1 or norm(m, h - 1) <= 124), "124", m)
        if m == 389:
            check(m + h == 466 and radical(m, 124) == 467, "sharp cutoff")
    check(contacts == [(92, 79, [22])], "contacts", contacts)
    print("925 finite rows passed (3 through 927). All shifts checked at the boundaries.")
    print("Only contact (k, m, maximizing shifts)", contacts[0])
    print("The cutoff is sharp. At m = 389 the exact onset is 466, the shortcut gives 467.")


if __name__ == "__main__":
    main()
