"""Exact reconstruction and fixed-prefix census for Onur Eşer's public 545 word.

The two repairs and the recovered precursor follow his manuscript §3.
With the first 273 values now fixed, count *all* upper halves, including
their Hamming distances from reflection. Standard library only.
"""

from collections import Counter
from hashlib import sha256
from itertools import product
from math import prod
from pathlib import Path

DIGEST = "71267cc6cd7dc2faa3fb641ea6339fa4936ad3c8876781df8dbe5e9586da4725"
PATH = Path(__file__).resolve().parents[1] / "data" / "Schur545.txt"
COLOURS = range(6)
LOW, HIGH = range(1, 274), range(274, 546)
TRIPLES = [(x, z - x, z) for z in range(2, 546) for x in range(1, z // 2 + 1)]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read_word():
    digits = PATH.read_bytes().strip()
    require(sha256(digits).hexdigest() == DIGEST, "unexpected witness")
    return [None] + [int(chr(c)) for c in digits]


def conflicts(word):
    return [
        (x, y, z)
        for x, y, z in TRIPLES
        if word[z] is not None and word[z] == word[x] == word[y]
    ]


def mirror(word):
    return word[:274] + word[272:0:-1]


def predecessor(word):
    lo = word[:274]
    for i, old, new in [
        (78, 5, 3),
        (92, 5, 2),
        (139, 5, 3),
        (160, 5, 0),
        (170, 2, 0),
        (182, None, 5),
    ]:
        require(lo[i] == new, f"current colour at {i}")
        lo[i] = old

    def units(w, u):
        return [w[(u * i) % 546] for i in range(546)]

    p = units(mirror(lo), 401)
    require((305 * 401) % 546 == 1 and units(p, 305) == mirror(lo), "inverse")
    require([i for i in range(1, 546) if p[i] is None] == [182, 364], "holes")
    require(not conflicts(p), "partial precursor")
    for i in LOW:
        f, dist = (5, 11, 4, 43, 79), (35, 31, 22, 22, 12)
        allowed = {
            j for j in range(5) if min(i * f[j] % 161, -i * f[j] % 161) >= dist[j]
        }
        if i >= 155:
            allowed.add(5)
        if i == 161 or i > 236:
            allowed = {5}
        if abs(3 * i - 546) <= 19:
            allowed = set(COLOURS)
        require(i == 182 or p[i] in allowed, f"list at {i}")
    return p


def propagate(w):
    """Filter the colour lists synchronously, without choices."""
    rejected = {}
    for x in LOW:
        for y in range(x, min(273, 545 - x) + 1):
            if w[x] == w[y]:
                rejected.setdefault((x + y, w[x]), (x, y))
    domains = {i: {c for c in COLOURS if (i, c) not in rejected} for i in HIGH}
    edges = [
        (i, j, w[j - i])
        for i in HIGH
        for j in range(i + 1, 546)
        if w[j - i] in domains[i] & domains[j]
    ]
    rounds = []
    while True:
        require(all(w[i] in domains[i] for i in HIGH), "lost witness")
        rounds.append(
            (sum(len(d) > 1 for d in domains.values()), sum(map(len, domains.values())))
        )
        updates = {}
        for i, j, c in edges:
            if c not in domains[i] or c not in domains[j]:
                continue
            if len(domains[i]) == 1:
                updates[j, c] = (j - i, i)
            if len(domains[j]) == 1:
                updates[i, c] = (j - i, j)
        if not updates:
            break
        for (i, c), why in updates.items():
            domains[i].remove(c)
            rejected[i, c] = why
    free_edges = [(i, j, c) for i, j, c in edges if c in domains[i] & domains[j]]
    return domains, free_edges, rounds, len(edges), rejected


def components(domains, edges):
    graph = {i: set() for i in HIGH if len(domains[i]) > 1}
    for i, j, _ in edges:
        graph[i].add(j)
        graph[j].add(i)
    todo = set(graph)
    while todo:
        start = min(todo)
        todo.remove(start)
        queue, part = [start], {start}
        while queue:
            new = graph[queue.pop()] & todo
            todo -= new
            part.update(new)
            queue.extend(new)
        yield sorted(part), [(i, j, c) for i, j, c in edges if i in part]


def count(domains, edges, reflected):
    fixed_gap = sum(
        len(domains[i]) == 1 and reflected[i] not in domains[i] for i in HIGH
    )
    poly = Counter({fixed_gap: 1})
    factors = Counter()
    for vertices, conditions in components(domains, edges):
        local = Counter()
        for colours in product(*(sorted(domains[i]) for i in vertices)):
            chosen = dict(zip(vertices, colours))
            if all(chosen[i] != c or chosen[j] != c for i, j, c in conditions):
                local[sum(chosen[i] != reflected[i] for i in vertices)] += 1
        factors[len(vertices), sum(local.values())] += 1
        new = Counter()
        for d, n in poly.items():
            for e, m in local.items():
                new[d + e] += n * m
        poly = new
    return poly, factors


def inclusion_exclusion(domains, edges):
    """A second count on the entire reduced system, with no graph splitting."""
    result = 0
    for subset in range(1 << len(edges)):
        forced = {}
        for p, (i, j, c) in enumerate(edges):
            if (subset >> p) & 1 and (
                forced.setdefault(i, c) != c or forced.setdefault(j, c) != c
            ):
                break
        else:
            result += (-1) ** subset.bit_count() * prod(
                len(domains[i]) for i in HIGH if i not in forced
            )
    return result


def blocked_extension(word):
    """Six local certificates using only entries 1,...,219 of the word."""
    for c, x in enumerate([134, 210, 208, 218, 206, 194]):
        y = 546 - x
        blockers = {
            word[i]: (i, y - i)
            for i in range(y - 219, y // 2 + 1)
            if word[i] == word[y - i]
        }
        require(1 <= x <= 219 and word[x] == c, "wrong fixed colour")
        require(set(blockers) == set(COLOURS) - {c}, "incomplete obstruction")
        print(f"546 impossible in colour {c}: {x}+{y}, blockers", sorted(blockers.items()))


def check():
    word = read_word()
    blocked_extension(word)
    require(
        len(TRIPLES) == 74256 and sum(x == y for x, y, _ in TRIPLES) == 272, "traversal"
    )
    require(not conflicts(word), "Schur witness")
    predecessor(word)
    reflected = mirror(word)
    repaired = reflected.copy()
    require(conflicts(repaired) == [(182, 182, 364)], "initial reflection")
    repaired[364] = 0
    require(conflicts(repaired) == [(43, 321, 364)], "first repair")
    repaired[321] = 3
    require(not conflicts(repaired) and repaired[:-1] == word[:-1], "second repair")
    require((repaired[545], word[545]) == (5, 0), "optional last switch")
    print("545 digits SHA256", DIGEST)
    print(
        "74256 unordered pairs including 272 doubles passed. Precursor and both repairs passed."
    )
    d, e, rounds, initial, why = propagate(word)
    print("Initial active constraints", initial)
    print("Non-singletons and remaining choices", rounds)
    for i in (364, 367, 321, 545):
        print(
            i,
            "allowed",
            sorted(d[i]),
            "blockers",
            [(c, why[i, c]) for c in COLOURS if c not in d[i]],
        )
    print("Remaining pair restrictions", e)
    require(d[321] == {3} and d[364] == {0} and d[545] == {0, 5}, "forced digits")
    require(
        rounds == [(211, 769), (124, 471), (64, 346), (51, 326), (49, 323)]
        and len(e) == 6,
        "reduction",
    )
    poly, factors = count(d, e, reflected)
    total = sum(poly.values())
    print(
        "Factors (component size, legal assignments) with multiplicities",
        sorted(factors.items()),
    )
    print("Fixed-prefix completions", total)
    print(
        "Distances from mirror",
        min(poly),
        "through",
        max(poly),
        "first coefficients",
        sorted(poly.items())[:4],
    )
    require(total == inclusion_exclusion(d, e) == 333976656936960, "counts disagree")
    require(min(poly) == 2 and poly[2] == 1, "closest completion")
    print("Independent inclusion-exclusion passed. The closest completion is unique.")
    return poly


if __name__ == "__main__":
    check()
