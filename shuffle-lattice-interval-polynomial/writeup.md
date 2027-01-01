# The interval polynomial of the shuffle lattices (Mühle, Conjecture 7.1)

**AI-assisted proof (Claude)**

## The question

H. Mühle, *Hochschild lattices and shuffle lattices*, European J. Combin. 103 (2022) 103521, arXiv:2008.13247, Section 7.3. For Greene's shuffle lattice Shuf(k, l) (all shuffles of subwords of a_1⋯a_k and b_1⋯b_l; w₁ ≤ w₂ iff w₂ arises from w₁ by deleting letters a_i and inserting letters b_j), put

G_{k,l}(x, y) = Σ_{u ≤ v} x^{rk u} y^{k+l−rk v},  rk w = #{a_i not in w} + #{b_j in w}.

> **Conjecture 7.1.** For n > 0, G_{n−1,1}(x, y) = (x + y + 1)^{n−2} (x² + y² + 1 + (n+1)(xy + x + y)).

## Result

**Theorem.** For all k, l ≥ 0, with w = x + y + 1 and e = xy + x + y,

G_{k,l}(x, y) = Σ_{j ≥ 0} C(k, j) C(l, j) e^j w^{k+l−2j},

equivalently Σ_{k,l} G_{k,l} s^k t^l = 1 / ((1 − ws)(1 − wt) − e·st).

For l = 1 this is w^{k+1} + k e w^{k−1} = w^{k−1}(w² + k e), and since w² = x² + y² + 1 + 2e, with k = n − 1 this is exactly Conjecture 7.1. At x = y = 1 it gives Greene's count Σ_j C(k,j)C(l,j) 3^{k+l−j} of intervals, consistent with his zeta polynomial (the case l = 1 is quoted as Theorem 5.9 in the paper).

## Proof

**Conjecture 7.1 directly (l = 1).** Let u have A-letter set S (|S| = s). If b ∈ u (s + 1 positions), v keeps b and deletes any subset of S: weight x^{k−s+1}(1+y)^s. If b ∉ u and b ∉ v: x^{k−s} y (1+y)^s. If b ∉ u and b ∈ v with |T| = t letters kept, b has t + 1 positions: x^{k−s} Σ_t C(s,t)(t+1) y^t = x^{k−s}((1+y)^s + s y (1+y)^{s−1}). Summing over S with z = 1 + y, Σ C(k,s) x^{k−s} z^s = w^k and Σ s C(k,s) x^{k−s} z^{s−1} = k w^{k−1}, so G_{k,1} = x(w^k + k z w^{k−1}) + y w^k + w^k + k y w^{k−1} = w^{k−1}(w² + k(xz + y)) = w^{k−1}(w² + k e). ∎

**General k, l.** Fix an interval u ≤ v. Each letter a_i is in exactly one of three states: *kept* (in u and v), *deleted* (in u only) or *absent* (in neither). Each b_j is *kept* (in u and v), *added* (in v only) or *absent*. The weight x^{rk u} y^{k+l−rk v} is the product of per-letter weights:

- a_i: absent x, deleted 1, kept y;
- b_j: kept x, added 1, absent y.

The words u and v agree on the kept letters. Merge them into one word W on the letters that are not absent, with W restricted to u's letters equal to u and W restricted to v's letters equal to v. Deleted and added letters never occur in the same word, so adjacent pairs (added, deleted) and (deleted, added) can be swapped freely, and every other adjacent pair is forced. So the merges of (u, v) form one class of words under these swaps. Each class contains exactly one word with no factor "added letter immediately followed by deleted letter" (move each deleted letter left past added letters; this is the Cartier–Foata/lexicographic normal form for the commutation of the two kinds of letters). Conversely, any word W whose A-letters (kept or deleted) come in the order of a_1⋯a_k and whose B-letters (kept or added) come in the order of b_1⋯b_l gives an interval (u, v) by restriction.

So G_{k,l} counts such words, with no factor (added)(deleted), times the absent letters. Apply inclusion–exclusion to the forbidden factors: each marked factor becomes a block M of weight −1·(1·1) that uses one A-letter and one B-letter. A word in the letters A (weight 1 + y, kept or deleted), B (weight 1 + x) and M (weight −1) with a, b, j occurrences can be formed in (a+b+j)!/(a! b! j!) ways. The absent letters fill in the A-order and B-order independently, giving Σ_k C(k, p) x^{k−p} s^k = s^p/(1 − xs)^{p+1} for p present A-letters, and likewise for B with y, t. With S = s/(1 − xs) and T = t/(1 − yt),

Σ_{k,l} G_{k,l} s^k t^l = 1/((1−xs)(1−yt)) · Σ_{a,b,j} (a+b+j)!/(a! b! j!) ((1+y)S)^a ((1+x)T)^b (−ST)^j
 = 1/((1−xs)(1−yt)(1 − (1+y)S − (1+x)T + ST)).

Expanding, (1−xs)(1−yt)(1 − (1+y)S − (1+x)T + ST) = 1 − ws − wt + (x² + y² + 1 + xy + x + y) st = (1 − ws)(1 − wt) − e st, since w² − e = x² + y² + 1 + xy + x + y. Finally [s^k t^l] 1/((1−ws)(1−wt) − e st) = Σ_j C(k,j)C(l,j) e^j w^{k+l−2j}, by expanding in powers of e st/((1−ws)(1−wt)). ∎

## Checks (computed)

- `scripts/check_brute.py` builds Shuf(k,l) and its order from the definition, sums the weights over all intervals, and compares with the direct formula and with Conjecture 7.1. They agree for n ≤ 5 by brute force and for n ≤ 6 as polynomial identities.
- `scripts/check_general.py` checks the general formula against brute force for (k,l) = (1,1), (2,2), (2,3), (3,2), (1,3), (3,3), (2,4).
- The generating-function simplification was checked symbolically with sympy.

## Earlier work

No earlier proof was found. Searches: GitHub issues and code ("shuffle lattice", "Hochschild lattice"); the 17 OpenAlex citers of the journal version, among them A. Ma, *On the bivariate characteristic polynomial of the shuffle lattice* (Discrete Math. 2026, arXiv:2409.17123), which proves the M-triangle conjectures of McConville–Mühle (Bubble Lattices II) but not this G-polynomial; Z. He's catalogue. McConville and Mühle's *Bubble Lattices II* (arXiv:2208.13683, its theorem on the F-triangle) proves a formula of the same shape, Σ_a C(m,a)C(n,a) q^a(q+1)^a(q+t+1)^{m+n−2a}, for the F-triangle of the noncrossing bipartite complex; that is a different polynomial and it does not mention Conjecture 7.1. The l = 1 case is a short computation, so this may be folklore; the general formula refines Greene's interval count (C. Greene, J. Combin. Theory A 47 (1988)).

## Lean

`lean/ShuffleIntervalPoly.lean` (352 lines, Lean 4.36.0 with Mathlib v4.36.0, standard axioms `propext`, `Classical.choice`, `Quot.sound` only, no `sorry`, no `native_decide`) proves the case l = 1, i.e. Conjecture 7.1, over any commutative ring:

- `ShufL.muhle_conjecture_7_1` : for n ≥ 2, G_{n−1,1}(x, y) = (x+y+1)^{n−2} (x² + y² + 1 + (n+1)(xy + x + y));
- `ShufL.muhle_conjecture_7_1_n1` : the case n = 1, in the form (x+y+1)·G_{0,1} = x² + y² + 1 + 2(xy + x + y);
- `ShufL.G_formula` : G_{k,1} = w^{k+1} + k e w^{k−1} for k ≥ 1.

Model. A word of Shuf(k, 1) is a pair (S, none) (letters a_i, i ∈ S, no b) or (S, some D), where D ⊆ S is a down-set of S: the letters a_i written before b. The order is Greene's definition: v's a-letters are among u's, b ∈ u implies b ∈ v, and if b is in both, the common a-letters before b agree (D_v = S_v ∩ D_u). The rank and G are as in the paper. `scripts/check_lean_encoding.py` compares this encoding with a brute-force computation on actual shuffle words for k ≤ 4 (identical polynomials). The general formula for all (k, l) is not in Lean.

## Status

Proved by hand; computer-checked. The case l = 1 (Conjecture 7.1) is complete in Lean.
