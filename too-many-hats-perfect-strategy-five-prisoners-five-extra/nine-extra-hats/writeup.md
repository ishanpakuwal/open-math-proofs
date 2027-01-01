# Five prisoners and nine extra hats: another perfect hat strategy

**AI-assisted proof (Claude)**

Source: Pratt, Wagon, Wiener, Zielinski, "Too Many Hats" (Math. Intelligencer 2019, arXiv 1810.08263).
- For n = 5 prisoners, the paper leaves open every k except k ≤ 4 and the k given by Teirlinck's theorem as quoted there (a(p − 1) ≥ n for every prime power p^a exactly dividing k + 1: k = 6, 10, 12, 16, 18, 22, 24, 26, 28, 30, 31, 36, ...).
- The main write-up of this folder ([../writeup.md](../writeup.md)) settles k = 5.

## New case: n = 5, k = 9 (14 colours)
- There is a perfect strategy. Equivalently, there is an OD_1(4,5,14): a set of 14·13·12·11 = 24,024 injective 5-words over 14 symbols, with every line (four positions fixed) hit exactly once.
- The set is a union of 22 orbits of PSL(2,13), acting on the colours as PG(1,13), colour 13 = ∞.
- The full list is in data/perfect_set_n5_k9_v14.txt. The orbit classes (x, y, square-class) are in data/orbit_classes_q13.txt.
- Independent check: code/chkv.py data/perfect_set_n5_k9_v14.txt 14 prints OK. All 120,120 lines are hit exactly once.
- k = 9 is not among the cases the paper lists, and Teirlinck's theorem as quoted there does not cover it (k + 1 = 10 = 2·5, and 1·(2 − 1) < 5).

## Lean (k = 9)
lean/TooManyHatsNine.lean: the same model and theorems as the k = 5 file, with 14 colours. It uses only the standard axioms (propext, Classical.choice, Quot.sound), no sorry and no native_decide; the table is checked with `decide +kernel`.
- Hats14.any_strategy_le: every strategy wins on at most 24,024 of 240,240 placements.
- Hats14.perfect_strategy: our strategy wins on exactly 24,024, so probability exactly 1/10.
- Hats14.perfect_design: 24,024 words with no two at Hamming distance 1.

## Method: orbit classes
- Colours are PG(1,q), with v = q + 1 and k = q − 4.
- A 5-tuple (t0, ..., t4) is sent by the unique Möbius map g with g(t0) = ∞, g(t1) = 0, g(t2) = 1 to (g(t3), g(t4)) = (x, y).
- For PSL invariance, also record whether det g is a square.
- A PSL(2,q)-invariant perfect set is then a choice of 2(q − 2) classes with exactly one per line class. That is a tiny SAT problem (code/pglf.py).

## What this symmetry gives
| q | k | PGL(2,q)-invariant | PSL(2,q)-invariant |
|---|---|---|---|
| 9 | 5 | none | yes (k = 5 result) |
| 11 | 7 | none | none |
| 13 | 9 | none | yes (new) |
| 17 | 13 | none | none |
| 19 | 15 | none | undecided |

- Extra position symmetries (code/sym.py):
  - q = 9: reversal; (1,0,3,2,4); the 5-cycle; reversal with (1,0,3,2,4) together.
  - q = 13: reversal; the 3-cycle (1,2,0,3,4); (1,0,3,2,4).
  - q = 17 and 19: none found with these symmetries.
- So PSL(2,q) gives no infinite family, and no cross-ratio formula was found. The q = 13 solution is not a Möbius or power map in x.
- k = 7 (12 colours) is still open; PSL(2,11) symmetry is impossible.

## Other groups for k = 7, 8, 11 (12, 13, 16 colours)
Code: code/grp.py (group generators) with code/od.py (orbit SAT, positions fixed). M11 was found inside M12 = ⟨PSL(2,11), (2 10)(3 4)(5 9)(6 7)⟩ by code/m11.py. Finished searches, each with positions fixed:
- 12 colours (k = 7): no perfect set invariant under M11 (3-transitive, order 7920), under PSL(2,11) fixing a point (order 660), under 11:10, or under PSL(2,11) on PG(1,11).
- 13 colours (k = 8): no perfect set invariant under PSL(3,3) (order 5616).
- 16 colours (k = 11): no perfect set invariant under AΓL(2,4), AGL(2,4) or AΓL(1,16).

These say nothing about sets with less symmetry: k = 7, 8 and 11 stay open.

## Earlier claims
We found no earlier answer for k = 9. Searched 1 Jan 2027: the web and GitHub for "OD(4,5,14)", strength-4 ordered designs and perpendicular arrays on 14 points, PSL(2,13) with ordered designs, and the hat puzzle with n = 5, k = 9. Bierbrauer and Edel, "Theory of perpendicular arrays", has nothing of strength 4 on 14 points (PGL(2,q) gives strength 3 only). Dukes, Ihringer and Lindzey (arXiv 1912.04500), on injection codes, have no entry for length 5 and distance 2 over 14 symbols; they note only that meeting the Singleton bound is equivalent to an ordered design. Not read, as for k = 5: Dukes, "Coding with injections" (Des. Codes Cryptogr. 65), and Bierbrauer's Handbook of Combinatorial Designs chapter VI.38.
