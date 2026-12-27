# How many probe states can be optimal for calibrating a one-qubit detector?

**AI-assisted proof (Claude)**

**Source.** S. Xiao, Y. Wang, D. Dong and J. Zhang, "Optimal and two-step adaptive quantum detector tomography", arXiv:2106.09255v2, Automatica 141, 110296 (2022), Section 3.2 and Appendix B.

**Conjecture (Appendix B).** Sets of M optimal probe states for one qubit exist if and only if M = 4, 6, 8, 12 or 20, "corresponding to the five platonic solids on the Bloch sphere".

**Answer.** The conjecture is false. For M ≥ 1, sets of M optimal probe states exist **if and only if M = 4 or M ≥ 6**, and they can be chosen distinct. The smallest number the conjecture misses is M = 7.

**How new this is.** In terms of Bloch vectors, the paper's conditions say exactly that the states form a spherical 2-design on the sphere. Y. Mimura (Graphs and Combinatorics 6 (1990), 369–372) proved that these exist exactly for N = 4 and N ≥ 6 points; this is quoted here from Hardin and Sloane, arXiv:math/0207211. So the mathematics was known. What this note adds is the link that settles the conjecture, a short self-contained proof with explicit states, and a Lean check. No earlier note that the conjecture fails was found. The conjecture is repeated in a UNSW thesis built on the same paper ("Quantum Detector and Process Tomography: Algorithm Design and Optimisation", Appendix D), which also lists as an open problem whether one-qubit sets other than the five Platonic solids exist. A 2024 paper that cites this work (arXiv:2402.08952) still lists only the five Platonic examples. The arXiv version and the thesis were read here; the typeset journal version was not.

**What it says physically.** It is a statement about designing experiments. In the paper's error model, any number of different probe states from 6 up can reach both optimal values at once (smallest error bound and smallest condition number), not only the Platonic numbers.

## Conditions

Write state j as ρ_j = (1 + v_j·σ)/2, with Bloch vector v_j. By equations (B.3) to (B.6) of the paper (with φ_j = v_j/√2), M states are optimal exactly when

1. |v_j| = 1 for every j,
2. Σ_j v_j = 0,
3. Σ_j v_j v_jᵀ = (M/3)·1.

## Existence for M = 4 and M ≥ 6

Split M = k + m with k = ⌊M/2⌋ and m = M − k; for M = 4 take k = 3, m = 1. Let s = 1/√(3km). Put k states in a regular k-gon at height ms on the Bloch sphere, and m states in a regular m-gon at height −ks.

- **On the sphere:** (ms)² = m/(3k) ≤ 1 and (ks)² = k/(3m) ≤ 1. For M = 4 the single state sits at the south pole, and the four states form a tetrahedron.
- **Condition 2:** the heights add up to k·ms − m·ks = 0. The horizontal parts cancel in each ring.
- **Condition 3:** the squared heights add up to k(ms)² + m(ks)² = km(k + m)s² = M/3. A regular polygon with at least 3 corners has the same second moment in x and y and no mixed term. The x and y entries are therefore equal, and since the trace is M, each is M/3.

The two rings lie at different heights, so all states are distinct. ∎

For M = 7 this is a triangle at height 2/3 and a square at height −1/2.

The other form of the conjecture, that every optimal set comes from a Platonic solid (Section 3.2), also fails at M = 6: with both triangles aligned, the construction is a triangular prism, not an octahedron.

## Non-existence for M ≤ 3 and M = 5

Let P_ij = δ_ij − 1/M − (3/M) v_i·v_j. Conditions 1 to 3 give P² = P, P symmetric, P_ii = 1 − 4/M, and every row of P sums to 0.

- Σ_j P_ij² = P_ii ≥ 0 forces M ≥ 4.
- For M = 5, P_ii = 1/5. By the Cauchy–Schwarz inequality P_ij² ≤ P_ii P_jj = 1/25. But the five squares in a row add up to 1/5, so every entry is ±1/5. Five such numbers can't add up to 0. ∎

The paper already proves the case M = 5.

## Higher dimensions

The paper also asks for which M optimal sets exist in dimension d, beyond M = d² and M = d(d+1). By its Theorem 1, optimal sets are exactly the equal-weight complex projective 2-designs of M pure states. A general theorem of Seymour and Zaslavsky ("Averaging sets", Adv. Math. 52 (1984), 213–240) then gives one for every sufficiently large M, in every dimension d. The exact list of M for d ≥ 3 is left open here, and this remark is not in Lean.

## What Lean checks

`ProbeStates.lean` (Lean 4.36.0, Mathlib v4.36.0) proves the full qubit result from the paper's definition of optimal probe states. It has no `sorry` and uses only the standard axioms.

- Definitions: a qubit state is a positive semidefinite 2 × 2 complex matrix of trace 1 (`IsState`). X is the parameterization matrix, with entries Tr(ρ_j Ω_b) in the basis Ω = I/√2, σ_x/√2, σ_y/√2, σ_z/√2 (`Xm`). The UMSE index is M Tr(XᵀX)⁻¹ (`umse`). The condition number is σ_max(X)/σ_min(X), where σ_max and σ_min are the supremum and infimum of |Xx| over unit vectors x (`cond`). A set of M states is optimal (`IsOptimal`) if XᵀX is invertible and both indices take the minimum values of the paper's Theorem 1 for d = 2: M Tr(XᵀX)⁻¹ = 20 and cond(X) = √3.
- `umse_ge` and `cond_ge`: these values are lower bounds for every set of states. This is Theorem 1 of the paper for d = 2, proved here by the Cauchy–Schwarz inequality.
- `isOptimal_iff`: a set of states is optimal if and only if equations (B.3) to (B.6) hold.
- `optimal_iff`: for M ≥ 1, M distinct optimal states exist if and only if M = 4 or M ≥ 6.
- `conjecture_false_from_definition`: the conjecture as printed is false.
- `ops_iff` and `conjecture_false` are the same statements for solutions of (B.3) to (B.6), as before.

## Numerical check

`check.py` (output in `check_output.txt`) builds the states for M = 4 and 6 to 200 and confirms the optimal eigenvalues to within 1e-14. For M = 5, a numerical search reached no better than 1.5% above the bound.
