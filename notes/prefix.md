# How much freedom remains after fixing the first 273 colours?

**Onur Eşer · Supplement to the two-colour preprint · 12 December 2026**

Take the six-colour word from [the original 545 construction, §3](https://github.com/Hephaestus-Zero/schur-545/releases/tag/v1). Number positions starting at 1 and colours from 0 to 5. We require no triple of a single colour with x + y = z, allowing x = y. The fixed part of the word is **labelled**. We do not divide the count by a group order.

## A finite count

For each upper position j from 274 to 545, delete colour c if j = u + v for lower positions u, v of colour c. For each pair of upper positions i < j, forbid the joint choice c at i and j when c is the colour of j − i. These restrictions exhaust the triples. Two upper addends already sum to at least 548, and the lower part is valid.

Whenever an endpoint of a forbidden joint choice is forced to c, delete c from the other endpoint. At the fixed point 49 positions have more than one option and just six pair restrictions survive. The resulting connected components can be counted separately.

| Positions per component | Legal assignments | Number of components |
|---:|---:|---:|
| 1 | 2 | 38 |
| 1 | 3 | 1 |
| 2 | 3 | 2 |
| 3 | 5 | 1 |
| 3 | 9 | 1 |

Their product is **2³⁸ × 3 × 3² × 5 × 9 = 333,976,656,936,960**. Inclusion–exclusion over the six remaining restrictions gives the same count. Both checks use the same initial reduction.

Now reflect the lower colours by assigning position j the colour of 546 − j. For each component weight its legal assignments by z to the power of the number of differences from this reflection. Multiply the resulting polynomials, including forced positions. The first terms are z² + 47z³ + 1083z⁴ + 16308z⁵. Thus the closest completion is unique. It changes position 364 to colour 0 and position 321 to colour 3. The published word also changes position 545 from 5 to 0, an optional choice. The largest distance is 50.

## A shorter prefix already excludes 546

Keep only positions 1 through 219. For each candidate colour c at 546 the following row gives a fixed input x of colour c and a forced input y of the same colour. Each other column lists a monochromatic pair of the indicated colour summing to y. Repeated entries are allowed.

| c | x | y | 0 | 1 | 2 | 3 | 4 | 5 |
|--:|--:|--:|---|---|---|---|---|---|
| 0 | 134 | 412 | — | 197+215 | 193+219 | 199+213 | 206+206 | 198+214 |
| 1 | 210 | 336 | 168+168 | — | 117+219 | 141+195 | 129+207 | 151+185 |
| 2 | 208 | 338 | 168+170 | 122+216 | — | 139+199 | 129+209 | 169+169 |
| 3 | 218 | 328 | 160+168 | 161+167 | 147+181 | — | 145+183 | 164+164 |
| 4 | 206 | 340 | 170+170 | 167+173 | 159+181 | 165+175 | — | 169+171 |
| 5 | 194 | 352 | 176+176 | 173+179 | 159+193 | 175+177 | 145+207 | — |

All the pairs lie in the fixed prefix. They exclude every colour except c at y. Since x + y = 546, the choice c at 546 is impossible. This exhausts the six colours. We make no minimality claim for 219. A search for a longer word must change at least one of these first 219 positions. The argument gives no general upper bound for S(6).

## Reproduction

Run `python3 -B scripts/analyse545.py` from the repository root. Compare [the log](../audit/prefix.txt), [the word](../data/Schur545.txt) and [the counting code](../scripts/analyse545.py). The code checks all 74,256 unordered input pairs. The prefix analysis was developed and written with substantial input from OpenAI Codex and is independent of the Lean proofs for two colours.
