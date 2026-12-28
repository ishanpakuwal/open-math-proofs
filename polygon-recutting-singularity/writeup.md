# Where the singularity of polygon recutting lands: the conjecture of Affolter, de Tilière and Melotti

**AI-assisted proof (Claude)**

## The problem

Niklas Affolter, Béatrice de Tilière and Paul Melotti, *The Schwarzian octahedron recurrence (dSKP equation) II: geometric systems*, Discrete & Computational Geometry (2024), DOI 10.1007/s00454-024-00640-2, arXiv 2208.00244, Section 7, Conjecture 7.8 (stated right after their Theorem on the Devron phenomenon, which is Glick's theorem).

Polygon recutting (Adler) is an integrable map on polygons. On the lattice z̃_{i,j} (i + j even), the vertex z̃_{i,j+2} is the reflection of z̃_{i,j} in the perpendicular bisector of the segment from z̃_{i-1,j+1} to z̃_{i+1,j+1}. Start from z̃_{i,0} = 0 for all even i (a singular polygon collapsed to a point), let y_i = z̃_{2i+1,1} and ϱ_i = |y_i|, and suppose the polygon is m-closed (y_{i+m} = y_i). Glick proved that row m is again constant, z̃_{i,m} = z'. The conjecture gives z' explicitly: for odd m as a ratio of sums over k-subsets I of {0, ..., m-1} (k = (m-1)/2) of signed products of y's and Vandermonde factors in ϱ², and for even m by a second formula of the same kind.

This is a statement of mathematics (discrete integrable geometry), not a claim about nature.

## The result

1. **Odd m: the conjecture is true, exactly as printed.** Every vertex z̃_{i,m} of row m satisfies z̃_{i,m} · den = (−1)^k · num, with num and den the paper's two sums. So z̃_{i,m} = (−1)^k num / den whenever den ≠ 0, which is the printed formula.
2. **Even m: the formula fails as printed**, already for m = 2. With y_0 = 1, y_1 = 2 every vertex of row 2 is 3, while the printed formula gives 6/7. (A non-collinear example: y_0 = 1, y_1 = 2i gives (−3+6i)/5 against the printed (48−6i)/65.) The correct even formula changes the printed one in two places only, so readers can judge whether it is a misprint:
   - in the denominator, the index set of the y-product changes from i ∈ I to i ∉ I (so it reads ∏_{i∈I} (−1)^i ϱ_i² · ∏_{i∉I} y_i · (Vandermonde factors), like the numerator);
   - the overall sign (−1)^{k+1} in front is dropped.
   With these two changes, z̃_{i,m} · den′ = num for every vertex of row m, and z̃_{i,m} = num / den′ when den′ ≠ 0.
3. **When a denominator is zero.** The theorems are stated as z̃ · den = num (or (−1)^k num). If den = 0 this says nothing about z̃ (and forces num = 0); the ratio form needs den ≠ 0.
4. **A unified, local form.** For every m, z' = R(∞), where R is the rational function of type (k, k) that interpolates the points (|y_i|², y_i) over the m odd initial vertices, with the origin (0, 0) added as one more node when m is even. In determinant form, with t_r = |y_r|²:
   - odd m = 2k+1: z' · det[ y_r t_r^c (c < k) | t_r^s (s ≤ k) ] = det[ y_r t_r^c (c < k) | t_r^s (s < k) | y_r t_r^k ];
   - even m = 2k+2: z' · det[ y_r t_r^c (c ≤ k) | t_r^s (1 ≤ s ≤ k+1) ] = det[ y_r t_r^c (c ≤ k) | t_r^s (1 ≤ s ≤ k) | y_r t_r^{k+1} ].
   This holds **at every vertex of every row j, with no closedness at all**: z̃_{i,j} is given by the same formula applied to the j consecutive values y_l whose vertices lie below it (the backward light cone). Under m-closedness all these windows are cyclic rearrangements of y_0, ..., y_{m-1}, which gives the conjecture and also reproves Glick's constancy.

## The idea of the proof

Use the Lax matrices of polygon recutting, A_e(μ) = μ − [[0, e], [ē, 0]] with e an edge vector (Adler; Izosimov's refactorization framework). On every elementary recutting quad, the two edge pairs (e, e') and (f, f') satisfy e + e' = f + f' and e'ē = f'f̄, which is exactly the condition for A_{e'}A_e = A_{f'}A_f. So the product of Lax matrices along a lattice path from the origin to a vertex does not depend on the path. After pulling out powers of μ by parity, it is a 2×2 matrix of polynomials in t = μ².

Two facts about this transport matrix P at vertex z̃_{i,j}:
- **Kernel:** for every initial odd vertex y in the backward cone of (i, j), the vector (y, μ) is in the kernel at t = |y|² (each edge factor kills it on the way, because each intermediate polygon still passes through 0 and y, by path independence).
- **Leading coefficients:** the top coefficients of the entries are 1 and −z̃_{i,j} (the sum of the edges), with degrees fixed by the parity of j.

So the first row (a(t), b(t)) of P gives, for each of the j cone values y_r, a linear equation y_r a(t_r) + b(t_r) = 0 (or with t_r b in the even case) in the unknown coefficients of a and b. a is monic, and the top coefficient of b is −z̃_{i,j}. Cramer's rule then gives the determinant formula. The paper's sums are the generalized Laplace expansion of these determinants along the y-columns: each block is a Vandermonde matrix.

## What Lean checks

File `lean/PolygonRecutting.lean`, Lean 4.36.0 with Mathlib, 1,293 lines, only the standard axioms (propext, Classical.choice, Quot.sound). Nothing is assumed beyond the definitions. The whole statement, including the paper's exact sums, is in Lean.

The setting: any lattice with z̃_{2i,0} = 0, z̃_{2i+1,1} = y_i and the recutting rule (reflection in the perpendicular bisector), with y m-periodic, and recutting defined for m−1 steps (the two neighbours of each reflection are distinct). ϱ_i² is written as |y_i|².

- `Recut.conj_odd`: odd m = 2k+1, every vertex of row m: z̃ · den = (−1)^k · num, with `numOdd` and `denOdd` written exactly as the paper's sums (sums over k-subsets I of {0, ..., m−1}, ∏_{i∈I} (−1)^i, the y-products, and ∏_{i<j in I} (ϱ_i² − ϱ_j²) for I and its complement). `Recut.conj_odd_ratio` is the printed ratio form when den ≠ 0.
- `Recut.conj_even_corrected` and `Recut.conj_even_corrected_ratio`: the even case with the corrected denominator `denEven` and the printed numerator `numEven`.
- `Recut.printed_even_false`: with m = 2 and y = (1, 2, 1, 2, ...), the vertices of row 2 equal 3, the printed formula (with `denEvenPrinted`, written exactly as printed) gives 6/7, and the corrected one gives 3.
- `Recut.vertex_odd`, `Recut.vertex_even`: the determinant formula at every vertex of every row j ≤ n, with no closedness.
- Main steps: Lax refactorization on a quad (`upd_quad`), path independence and the kernel property (`P_right`, `P_ker`), degree and leading-coefficient invariants (`P_inv`), Cramer's rule (`odd_cramer`, `even_cramer`). Then a generalized Laplace expansion along a set of columns, proved from multilinearity of the determinant (`Lap.laplace`). Next, the sign of the shuffle permutation, (−1)^{ΣS + C(a,2)} (`Lap.sign_pS`), and the Vandermonde evaluation of each block (`Lap.laplace_vdm`). Last, the four determinant evaluations against the paper's sums (`det_MO`, `det_MOupd`, `det_ME`, `det_MEupd`).

## Checks

`check.py` (sympy and mpmath) checks the same identities by computer, independently of Lean: the paper's odd sums against the determinants (exactly, m = 3, 5, 7), the corrected even sums (m = 2, 4, 6, 8). It also runs polygon recutting on random closed polygons for m = 2 to 9 at 40 digits: the row-m vertices agree with the determinant formula and the corrected even formula to about 1e-37 or better, the printed formula agrees for odd m and is off by order 1 for even m, and it recomputes the exact m = 2 counterexample.

## Earlier claims

Searched before the proof work and again afterwards: the GitHub search of repository names, descriptions and READMEs (arXiv id, author names, topic words), code and issues, the large AI-results collections, Zixuan He's catalogue of 13,730 titles, DataCite (Zenodo, including deleted records) with three queries, and the web, including later papers on recutting and dSKP (Stiegler, arXiv 2507.16432; Affolter, George, Glick, arXiv 2601.08944). No earlier claim, proof or correction of this conjecture was found.
