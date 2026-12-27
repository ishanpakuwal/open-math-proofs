# Damm–Faßbender Conjecture 22 (conjugate almost-hollowization) is false for every n ≥ 3

**AI-assisted proof (Claude)**

## Sources

- T. Damm and H. Faßbender, *Simultaneous hollowisation, joint numerical range, and stabilization by noise*, arXiv:1910.08813 (v2 Jan 2020); SIAM J. Matrix Anal. Appl. (2020), doi 10.1137/19M1294265.
  - Definition: a square matrix is *hollow* if its whole diagonal is 0. It is *almost hollow* if a_ii = 0 for i = 1, …, n−2 and a_{n−1,n−1} = −a_{nn}.
  - Proposition 5(b) of the paper: for traceless real A, B there is an orthogonal V with VᵀAV hollow and VᵀBV almost hollow.
  - > **Conjecture 22.** Consider A, B ∈ ℝ^{n×n} with trace A = trace B = 0. There exists an orthogonal matrix V ∈ ℝ^{n×n} such that VᵀAV is hollow and VBVᵀ is almost hollow.
- D. R. Nicholus, *Zeroing diagonals, conjugate hollowization, and characterizing nondefinite operators*, arXiv:2508.00096 (v2, July 2026).
  - Its abstract says: "We prove the conjecture by Damm and Faßbender that, for real traceless matrices L, M, there exists orthogonal R such that diag(RᵀLR) = (0, ..., 0, 0, 0) and diag(RMRᵀ) = (0, ..., 0, ∗, ∗)" (Theorem 5.4(a), Corollary 5.5(a)).

## Result

**Theorem.** Let n ≥ 3, L = diag(−(n−1), 1, …, 1) and M = E₁₂ + E₂₁ (a single symmetric pair of ones off the diagonal). Both are real and traceless. There is no orthogonal R with RᵀLR hollow and (RMRᵀ)₁₁ = 0. In particular, RMRᵀ is never almost hollow when RᵀLR is hollow.

So Conjecture 22 is false for every n ≥ 3. For n ≤ 2 it holds trivially: hollowize L, and for n = 2 almost-hollow is automatic for a traceless matrix. Theorem 5.4(a) and Corollary 5.5(a) of arXiv:2508.00096 are false as stated.

**Proof.** Let R be orthogonal.
1. The i-th diagonal entry of RᵀLR is Σ_j R_{ji}² L_jj = −(n−1)R_{1i}² + (1 − R_{1i}²) = 1 − n R_{1i}².
2. So RᵀLR is hollow iff R_{1i}² = 1/n for every i. That is, the **first row** of R is s/√n for a sign vector s ∈ {±1}ⁿ.
3. The (1,1) entry of RMRᵀ is r₁ᵀ M r₁, where r₁ is that first row. It equals 2R_{11}R_{12} = 2s₁s₂/n = ±2/n ≠ 0.
4. Since n − 2 ≥ 1, almost-hollowness requires this entry to be 0. ∎

**Smallest example (n = 3).** L = diag(−2, 1, 1) and M = [[0,1,0],[1,0,0],[0,0,0]]. Every R hollowizing L has first row (±1, ±1, ±1)/√3, and then (RMRᵀ)₁₁ = ±2/3.

## The proof in arXiv:2508.00096

- **Statements that fail:** arXiv:2508.00096, Theorem 5.4(a) and Corollary 5.5(a), the real orthogonal case.
- **Where:** Lemma 5.3(a), which is used as the n = 3 base case of Theorem 5.4(a). The lemma chooses the last orthogonal factor as a Householder matrix whose first column v satisfies vᵀMv = m. But the (1,1) entry of RMRᵀ depends on the first *row* of the whole product R = R₁⋯R_{n−1}, and that row is not v in general.
- **Not affected by this example:** the paper's Hermitian/unitary statement, Theorem 5.4(b). With complex entries, a first row of moduli 1/√n can still give a zero (1,1) entry. This write-up does not check that theorem.

## What stays open

- **Permuted positions.** If "almost hollow" is relaxed to allow the two free diagonal entries anywhere, the counterexample does not apply. For L = diag(−2,1,1), a tetrahedral averaging argument shows the relaxed form is always attainable for n = 3. Random searches over 400 traceless 3×3 pairs also always found a solution. The relaxed conjecture is open.
- **The paper's application.** Damm–Faßbender's stabilization results use only Proposition 5, which is unaffected.

## Checks (verify.py, output in verify_output.txt)

- n = 3, 4, 5: 200 local minimisations over O(n) of |diag(RᵀLR)|² + (RMRᵀ)₁₁² never go below 0.41, 0.24, 0.15 respectively. This is consistent with the proof; the proof itself needs no computation.
- Sign rows give r₁ᵀMr₁ = 2/n exactly.

## Prior-art check (2026-12-26)

- Found arXiv:2508.00096, which claims a proof. The example above contradicts it in the real case.
- A public [GitHub issue](https://github.com/the-omega-institute/trureturing/issues/40360) of 5 December 2026 had already proposed the same pair of matrices, as a candidate counterexample for every n ≥ 3, with the same value 2/n. The issue says that its own attempt ended without a complete mathematical result. We read the issue text but could not open its three comments. The proof here was found separately and is checked in Lean.

## Lean check

`ConjugateHollowization.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound).

* **Checked:** the Theorem and that Conjecture 22 is false, for every n ≥ 3 (`main`, `conjecture_false`). The conjecture is stated in Lean as `Conjecture22 n`, with the definitions of hollow and almost hollow given above.
* **Assumed:** nothing.
* **Not in Lean:** the unitary remark, the relaxed version with permuted positions, and the discussion of where the claimed proof in arXiv:2508.00096 goes wrong.
