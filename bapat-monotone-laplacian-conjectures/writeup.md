# Bapat's 2014 monotonicity conjectures for Laplacians on trees are false

**AI-assisted proof (Claude)**

**Status.** Counterexample found 2026-12-26. The 4-vertex counterexample is checked by hand and by a complete Lean 4 / Mathlib proof (`BapatCounterexample.lean`, no `sorry`, only the standard axioms propext, Classical.choice, Quot.sound). The 11-vertex "natural" counterexample is checked by a rigorous exact-arithmetic script (`harary_check.py`).

## The conjectures

R. B. Bapat, *Monotonicity properties of certain Laplacian eigenvectors associated with trees*, arXiv:1411.0210 (2014). For a symmetric matrix A, its Laplacian A^L has off-diagonal entries −a_ij and diagonal entries Σ_{j≠i} a_ij. "Case (i)/(ii)" is Fiedler's description of a Fiedler vector of a tree: (i) no zero entry, a unique sign-change edge, and |f| increasing away from it; (ii) a unique zero vertex adjacent to a nonzero one, and monotone values along paths from it.

- **Conjecture 1.** T a tree, A symmetric nonnegative with a_ij ≤ a_ik whenever j ~ k and d_ij > d_ik (i, j, k distinct). Then some eigenvector of A^L for λ_2 satisfies Case (i) or (ii).
- **Conjecture 2.** Same with a_ij ≥ a_ik. Then some eigenvector for the largest eigenvalue does.

A = adjacency matrix gives Fiedler's theorem; A = distance matrix gives the Nath–Paul conjecture, which is TRUE: see the companion proof `../nath-paul-distance-laplacian/proof.md`. Bapat proved both conjectures for paths.

## Observation: the two conjectures are equivalent

If A satisfies the hypothesis of Conjecture 1 and c ≥ max a_ij, then A' = c(J − I) − A is nonnegative and satisfies the hypothesis of Conjecture 2 (strictness preserved), and A'^L = c(nI − J) − A^L. On 1^⊥ the eigenvectors agree and eigenvalues map μ ↦ cn − μ, so λ_2(A^L) ↔ λ_max(A'^L) with the same eigenvectors. Hence a counterexample to one gives a counterexample to the other.

## Counterexample (n = 4, the star K_{1,3})

Center 0, leaves 1, 2, 3. Take

a01 = 2, a02 = 2, a03 = 3, a12 = 1, a13 = 0, a23 = 0.

Hypothesis of Conjecture 1 holds strictly: for each leaf i the leaf–leaf entries a_ij are < a_i0 (1, 0 < 2; 1, 0 < 2; 0, 0 < 3). (The center imposes no condition.)

A^L =
```
 7 -2 -2 -3
-2  3 -1  0
-2 -1  3  0
-3  0  0  3
```
Eigenvalues: 0 (vector 1), 4 (vector (0,1,−1,0)), and on the symmetric part f = (1, y, y, z), the equations −2+2y = λy, −3+3z = λz, 1+2y+z = 0 give λ² − 12λ + 24 = 0, i.e. λ = 6 ± 2√3. So the spectrum is {0, 6−2√3 ≈ 2.536, 4, 6+2√3}, λ_2 = 6 − 2√3 is **simple**, and its eigenvectors are the multiples of

f = (1, −(2+√3), −(2+√3), 3+2√3).

f has no zero entry, so Case (ii) fails; f changes sign on both edges {0,1} and {0,2}, so the sign-change edge is not unique and Case (i) fails. Since λ_2 is simple, **no** eigenvector for λ_2 works: Conjecture 1 is false.

**Conjecture 2:** with c = 3, A' has a01 = a02 = 1, a03 = 0, a12 = 2, a13 = a23 = 3 (strictly increasing with distance from each leaf); its largest eigenvalue 12 − λ_2 = 6 + 2√3 is simple with the same eigenvector f. Conjecture 2 is false.

Lean (`BapatCounterexample.lean`) proves: the matrix is the Laplacian of A; the strict hypotheses (by `decide`); every eigenvalue is one of 0, 6−2√3, 4, 6+2√3 (and for A': 0, 6−2√3, 8, 6+2√3); every eigenvector for 6−2√3 is a multiple of f; and every nonzero eigenvector for λ_2 (resp. λ_max of A') has two sign-change edges and no zero entry (`counterexample`, `counterexample2`).

## A natural counterexample: the reciprocal distance (Harary) matrix

Conjecture 1 also fails for A = (1/d_ij), the matrix behind the reciprocal distance Laplacian, on the 11-vertex tree with edges
0-1, 0-7, 0-10, 1-2, 1-5, 1-6, 2-3, 2-4, 7-8, 8-9.
λ_2 ≈ 2.90327 is simple (λ_3 ≈ 3.83035), the eigenvector has no zero entry and a unique sign-change edge {0,1}, but on the pendant edge 0–10 we get |f_10| ≈ 0.003804 < |f_0| ≈ 0.004492, so |f| decreases moving away from the characteristic edge: Case (i) fails. `harary_check.py` verifies this rigorously (exact characteristic polynomial, root isolation, exact residual of a rational approximate eigenvector, Davis–Kahan bound 1e-30 versus a margin 6.9e-4). By the equivalence above, a'_ij = 1 − 1/d_ij (an increasing function of distance) is a counterexample to Conjecture 2 on the same tree.

Computed (not proved): among unweighted trees with A = φ(d) for φ ∈ {1/d, 1/d², d^0.25, d^1.5, log(1+d), e^{3d}, …}, the first failures appear at 9–12 vertices; A = d, d², √d, 2^d and 2^{−d} gave no failure up to 12 vertices.

## Prior art

**Claimed earlier.** [vmoney12/math-conjecture-hunts](https://github.com/vmoney12/math-conjecture-hunts/tree/main/spectral/bapat-tree-eigenvectors) (27 November 2026) states that both conjectures are false, also with a counterexample on the 4-vertex star, and with another on 7 vertices whose weights depend only on distance. It has exact computer algebra checks and no Lean. We read its README and did not run its scripts. The counterexamples here were found separately, and the 4-vertex one is checked in Lean.

Searched (2026-12-26): extended web searches on the conjectures and on the paper; papers citing arXiv:1411.0210 (Deshpande–Lather arXiv:2609.04768; Gupta–Lather–Balaji, Arch. Math. 2026, which proves only sign-connectivity for the distance case); GitHub code and issue search; Zenodo API. These searches missed the write-up above.

## Files
- `BapatCounterexample.lean` — Lean 4 (v4.36.0) + Mathlib proof for the 4-vertex example.
- `harary_check.py` — exact verification of the 11-vertex Harary example.
