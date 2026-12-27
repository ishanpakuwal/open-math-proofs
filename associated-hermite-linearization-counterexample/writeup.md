# Integrals of products of associated Hermite polynomials: Drake's matching conjecture is false

**AI-assisted proof (Claude)**

**Status:** Disproved, by an explicit counterexample checked by exact computation. This concerns Conjecture 2.2 of D. Drake, *The combinatorics of associated Hermite polynomials*, arXiv:0709.0987 (v3, 2008), published in European J. Combin. 30 (2009). We read the arXiv version; the published version was not read.

## The conjecture

The associated Hermite polynomials satisfy

H_0 = 1,  H_1 = x,  H_{n+1}(x;c) = x·H_n(x;c) − (n − 1 + c)·H_{n−1}(x;c).

They are orthogonal for the linear functional L_c whose moments μ_n are given by Dyck paths in which a down-step from height j has weight j − 1 + c (so μ_2 = c, μ_4 = 2c² + c, μ_6 = 5c³ + 7c² + 3c).

An **inhomogeneous matching** on [n_1] ⊔ … ⊔ [n_k] is a perfect matching with no edge inside a single block. The blocks are placed left to right, so all vertices lie in one row. In the **rightmost-choice weighting**, an edge (a, b) gets weight c if no edge (p, q) has a < p < b < q (no right crossing), and weight 1 otherwise.

**Conjecture 2.2 (Drake).** L_c(∏_{i=1}^k H_{n_i}(x;c)) is the generating function of inhomogeneous matchings on ⊔[n_i], with the blocks arranged in weakly increasing order of size, under the rightmost-choice weighting.

At c = 1 this is the classical theorem of de Sainte-Catherine–Viennot and Zeng for ordinary Hermite polynomials. Drake checked the case k = 2 (orthogonality) and the examples L_c(H_2³) and L_c(H_3 H_3 H_4).

## Result

**Counterexample.** Take k = 3 and n_1 = n_2 = n_3 = 4. All blocks have the same size, so the order is forced. Then

- L_c(H_4³) = c(c+1)(c+2)(c+3)(c² + 17c + 54) = c⁶ + 23c⁵ + 167c⁴ + 517c³ + 696c² + 324c,
- the matching generating function is c⁶ + 17c⁵ + 137c⁴ + 487c³ + 726c² + 360c.

They differ by 6c(c−1)(c+1)(c+2)(c+3). They agree at c = 1, where both give 1728, as the classical theorem requires.

The left side can be checked by hand from the linearization formula (Markett; Drake's Theorem 2.1):

H_4·H_4 = Σ_j f(4,4,j) H_{8−2j}, where f(N,M,j) = Σ_k C(N−j,k) C(M−j,k) (j−k+1)\_k (N+M−2j+c)\_{j−k}.

By orthogonality, L_c(H_4³) = f(4,4,2)·L_c(H_4²) = f(4,4,2)·(c)_4. Here

f(4,4,2) = (c+4)(c+5) + 8(c+4) + 2 = c² + 17c + 54.

The right side is a finite sum over the 1,728 perfect matchings of 12 points that have no edge inside a block. For example, its coefficient of c is 360, not 324.

## Smallest failures

`check_all.py` compares the two sides exactly, as polynomials in c, for every multiset of block sizes with total ≤ 12 and k = 2, …, 5 blocks.

- Every case with total ≤ 8 agrees, as does every case with k = 2.
- The first failures have total 10: (1,3,3,3), (2,2,3,3) and (1,1,2,3,3). For each of these the difference is 3c(c−1)(c+1)(c+2).
- At total 12 there are ten more failures, among them (4,4,4) and (3,3,3,3). The output is in `check_all_output.txt`.

The failure is not an artefact of the block order. `other_orders_and_weightings.py` tries every arrangement of the blocks, under four natural weightings: no right crossing, no left crossing, not nested, nesting nothing. For (4,4,4) and (1,3,3,3) no arrangement and weighting gives L_c. (For (2,2,3,3), only the non-monotone order 3,2,2,3 works.)

## How the computation was checked

- The code reproduces every value printed in the paper:
  - the moments μ_0 to μ_6;
  - L_c(H_n H_m) = δ_{nm}·(c)_n;
  - L_c(H_2³) = c³ + 4c² + 3c;
  - the three generating functions for [3]⊔[3]⊔[4], [3]⊔[4]⊔[3] and [4]⊔[3]⊔[3];
  - L_c(H_3 H_3 H_4) = c(c+1)(c+2)(c+3)(c+8).
- The moments were computed in two independent ways: from Dyck paths, and from matchings under the nonnested weighting (Drake's Theorem 1.2). The two agree.
- The statement of Conjecture 2.2 was compared with the rendered page 7 of the arXiv PDF.

## Notes

- The integrals themselves still seem to have nonnegative coefficients (for example, L_c(H_4³) above), so some other combinatorial model may exist. Only the specific model in Conjecture 2.2 fails.
- **Prior work.** We found no earlier report of this counterexample. We checked web searches, Ismail–Kasraoui–Zeng arXiv:1112.0970 (combinatorics of linearization coefficients), and the open-problem catalogs and AI-written result repositories.

## Lean check

`DrakeCounterexample.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound). It uses no `native_decide`.

Checked in Lean:
- H_n(x;c) is defined by its recurrence, the moments μ_n by weighted Dyck paths (down-step from height j weighs j − 1 + c), and L_c by linearity from the moments.
- The inhomogeneous matchings are enumerated by an explicit function, and Lean proves that it lists exactly the perfect matchings of {0, …, N−1} (each once, `mem_matchings`, `gen_nodup`). The rightmost-choice weight is defined as above.
- For the block sizes (1, 3, 3, 3) and c = 2 (a smaller failure than (4,4,4), found by `check_all.py`): L_2(H_1 H_3³) = 1872, while the matchings give 1800 (`conjecture_2_2_false`). Hence the conjecture, stated for every c and every weakly increasing list of block sizes, is false (`not_conjecture22`).

Assumed: nothing. By hand or by script only: the (4,4,4) polynomials above, the other block orders and weightings, and the search over all totals ≤ 12.
