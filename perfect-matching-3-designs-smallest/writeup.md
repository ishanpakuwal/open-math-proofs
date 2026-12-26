# The smallest non-trivial 3-designs of perfect matchings

**AI-assisted proof (Claude)**

## The question

Bamberg and Klawuhn, *On the association scheme of perfect matchings and their designs*, arXiv:2507.00813 (Algebraic Combinatorics 9(3) (2026)), Section 6, open question (3):

> Can we construct any non-trivial (n − 3, 1, 1, 1)-factorisation?

By their Definition 4.1, a non-empty set D of perfect matchings of K_{2n} is an (n − 3, 1, 1, 1)-factorisation of index c if every set of three pairwise disjoint edges lies in exactly c members of D. "Non-trivial" is read here as D ≠ all perfect matchings, the same reading the earlier answers use.

## Earlier answers (credit)

- **Explicit example on 16 points.** KenWuqianghao/kenwu-lab (GitHub, entry "perfect-matching-3-designs", 10 December 2026) gives two examples on K_16, built from orbits of PSL(2,7) ≀ S_2 (index 63) and of 2⁴:A_7 (index 72).
- **Existence for large n.** sparklesviii23/solved-conjectures (GitHub, result 131) proves that such designs exist for all sufficiently large n, using the Kuperberg–Lovett–Peled existence theorem. That argument gives no explicit example and no bound on n.

So the question itself had already been answered before this work. What follows adds the **smallest possible order**.

## Result

**Theorem.** The least n for which K_{2n} has a non-trivial (n − 3, 1, 1, 1)-factorisation is n = 6, that is, 12 points. Explicit examples exist on 12 points with index 6 and 7, and hence also index 8 and 9 by taking complements. There is also an explicit example on 14 points with index 12.

### Why n ≤ 5 is impossible

- **n = 3 and n = 4.** Three disjoint edges already determine the whole perfect matching. For n = 3 they are the matching; for n = 4 the remaining two points form the fourth edge. So each triple lies in exactly one perfect matching in total. A set D in which every triple lies in c ≥ 1 members must therefore contain every perfect matching, which makes it trivial.
- **n = 5.** Each triple of disjoint edges lies in exactly 3 perfect matchings of K_10, one for each perfect matching of the remaining 4 points. So the index is 1, 2 or 3, and index 3 means D is everything. Bamberg and Klawuhn show that index 1 is impossible: in their language, a (2,1,1,1)-factorisation of index 1 does not exist (their Corollary 4.17, which they derive from Corollary 4.16). The complement of an index-2 design is an index-1 design, so index 2 is impossible too.

### The examples

- **12 points, index 7 and index 6.** The points are the projective line over GF(11), labelled 0–10 with ∞ = 11. D is a union of orbits of the affine group AGL(1,11) = {x ↦ ax + b}, which has order 110 and fixes ∞.
  - The index-7 design has |D| = 4,851 of the 10,395 perfect matchings. Every one of the 13,860 triples of disjoint edges lies in exactly 7 members.
  - The index-6 design has |D| = 4,158, and every triple lies in exactly 6 members.
  - The matching sets are listed in `d12_c7.json` and `d12_c6.json`.
- **14 points, index 12.** D is a union of 19 orbits of PGL(2,13), with |D| = 15,444 of 135,135. Every one of the 45,045 triples lies in exactly 12 members. The matching set is listed in `d14_c12.json`. The same search also finds index 15 there.

The examples were found by a Kramer–Mesner style search. `orb.py` and `dump.py` compute the group orbits on matchings and on triples, then solve the 0/1 system "orbit-sum = c on every triple orbit" with the HiGHS integer solver in SciPy. For the record, the full groups PGL(2,11) and PSL(2,11) admit no such design on 12 points for any index from 1 to 7.

### Checking

`verify.py` is independent of the search. It reads a list of matchings, checks that each one is a perfect matching and that none is repeated, and lists all triples of pairwise disjoint edges on the point set. It then counts, for each triple, how many listed matchings contain it. All three files pass, as recorded in `verify_output.txt`:

| file | points | \|D\| | all matchings | triples | count on every triple |
|---|---|---|---|---|---|
| d12_c6.json | 12 | 4,158 | 10,395 | 13,860 | 6 |
| d12_c7.json | 12 | 4,851 | 10,395 | 13,860 | 7 |
| d14_c12.json | 14 | 15,444 | 135,135 | 45,045 | 12 |

## Status

- **Proved:** n = 6 is the least order. The lower bound uses Bamberg–Klawuhn's index-1 result at n = 5. The upper bound is the explicit example, checked by exact counting.
- **Open:** index 1 on 12 points is impossible (Bamberg–Klawuhn). Which other indices occur on 12 points is not settled here; we found 6, 7, 8 and 9 and did not search exhaustively without symmetry.

## Lean check

`MatchingDesigns.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound).

* **Checked:** the smallest number of points carrying a non-trivial 3-design of perfect matchings is 12, i.e. n = 6 (`smallest_order`), and designs of index 6, 7, 8 and 9 exist on 12 points (`twelve_points`).
* **Assumed:** nothing. The cited index-1 impossibility on 10 points (Bamberg–Klawuhn) is proved in the file as well.
* **By script:** the 14-point example and the group-orbit search that found the examples.
