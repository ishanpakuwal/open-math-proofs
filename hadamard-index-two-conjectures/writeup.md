# Two conjectures on the index of Hadamard multiplication

**AI-assisted proof (Claude)**

**Source.** G. Corach and D. Stojanoff, *Index of Hadamard multiplication by positive matrices II*, Linear Algebra Appl. 332–334 (2001), arXiv [math/9911152](https://arxiv.org/abs/math/9911152) (1999). The first conjecture follows Theorem 2.8 (Remark 2.9 in the arXiv version, Remark 3.5 in the journal version). The second opens the section on the Frobenius norm.

## Setting

A is a positive semidefinite n × n complex matrix, A∘B is the entrywise product, and J is the all-ones matrix.

- I(A) is the largest λ ≥ 0 with A∘B ≥ λB for every B ≥ 0. Equivalently, A ≥ λJ.
- For a unitarily invariant norm N, I(N, A) is the largest λ ≥ 0 with N(A∘B) ≥ λN(B) for every B ≥ 0. For the spectral norm write I(sp, A). Always I(A) ≤ I(sp, A).

**Conjecture 1.** If I(A) = I(sp, A) ≠ 0, then every entry of A is nonnegative. (The authors prove it for n = 2.)

**Conjecture 2.** For every unitarily invariant norm N, the index I(N, A) is attained at a rank one projection. (The authors know it for the spectral norm and prove it for the Frobenius norm.)

## Results

**Theorem 1.** I(A) = I(sp, A) ≠ 0 if and only if there is a vector u ≥ 0 with Au = (1, …, 1)ᵀ and D^{1/2} A D^{1/2} ≤ 1, where D = diag(u). Both indices then equal 1/Σuᵢ.

**Corollary.** Conjecture 1 is false for n = 3. Take

    A = [ 11  −1   2 ]
        [ −1  11   2 ]
        [  2   2   8 ]

A is positive definite, I(A) = I(sp, A) = 4, and A has a negative entry.

**Theorem 2.** Conjecture 2 is false for n = 3. Take N = the Ky Fan 2-norm (the sum of the two largest singular values) and A the matrix with diagonal entries 1 and all other entries −1/2. Every rank one projection P has N(A∘P)/N(P) = 1, but I(N, A) ≤ 3/4.

**Theorem 3.** Conjecture 2 is true for every Schatten norm: for 1 ≤ p < ∞ and every A ≥ 0, I(‖·‖_p, A) is attained at a rank one projection. This is a short extension of the authors' own argument for the Frobenius norm (p = 2, Proposition 3.1 in the arXiv version), with McCarthy's inequality in place of the step that is special to p = 2.

When A has nonnegative entries, the condition D^{1/2} A D^{1/2} ≤ 1 follows from Au = (1, …, 1)ᵀ by Perron–Frobenius, so Theorem 1 contains the authors' Theorem 2.8.

Part of the "only if" direction is theirs: they note in Remark 2.9 (arXiv version) that equality of the two indices gives a vector u ≥ 0 with Au = (1, …, 1)ᵀ without any assumption on signs. The contraction condition D^{1/2} A D^{1/2} ≤ 1, which turns this into an equivalence, is the new part.

## Proof of Theorem 1

*If.* Let s = Σuᵢ. It is positive because Au ≠ 0. With P = 1 − s⁻¹u(1, …, 1) we get P\*AP = A − s⁻¹J, so A ≥ s⁻¹J and I(A) ≥ 1/s. Let xᵢ = (uᵢ/s)^{1/2}, a unit vector. Then A∘xx\* = s⁻¹D^{1/2}AD^{1/2} ≤ s⁻¹, so I(sp, A) ≤ 1/s. Since I(A) ≤ I(sp, A), both equal 1/s.

*Only if.* Write λ for the common value.

The spectral index is attained at a rank one projection xx\*. To see this, let x minimise ‖A∘xx\*‖ over unit vectors, with minimum μ. If B ≥ 0 has spectral decomposition Σ b_k v_k v_k\*, then B ≥ b_k v_k v_k\*, so ‖A∘B‖ ≥ b_k‖A∘v_k v_k\*‖ ≥ b_k μ for every k. Hence ‖A∘B‖ ≥ μ‖B‖.

So ‖A∘xx\*‖ = λ. Put yᵢ = |xᵢ|², so Σyᵢ = 1. Then ⟨Ay, y⟩ = ⟨(A∘xx\*)x, x⟩ ≤ λ, while A ≥ λJ gives ⟨Ay, y⟩ ≥ λ. Therefore A − λJ ≥ 0 has zero quadratic form at y, so (A − λJ)y = 0 and Ay = λ(1, …, 1)ᵀ. Take u = y/λ. Up to a diagonal unitary, D^{1/2}AD^{1/2} is λ⁻¹(A∘xx\*), which is ≤ 1. ∎

*The example.* The row sums of A are 12, so u = (1/12, 1/12, 1/12). Also 1 − A/12 = (1/12)rrᵀ with r = (1, 1, −2), which is ≥ 0. Finally A = 6 + 2J + 3wwᵀ with w = (1, −1, 0), so A is positive definite. The indices equal 1/(3/12) = 4.

The idea is that D^{1/2}AD^{1/2} only has to be a contraction fixing a nonnegative vector. For n = 2 that forces nonnegative entries; for n ≥ 3 a second eigenvector with a large eigenvalue can push an entry below zero.

## Proof of Theorem 2

A is the Gram matrix of three unit vectors in the plane at angles of 120°, so it has rank 2.

For a unit vector x, A∘xx\* = diag(x) A diag(x)\* is positive semidefinite of rank at most 2, so its Ky Fan 2-norm is its trace, Σ|xᵢ|² = 1. Also N(xx\*) = 1.

Now take B = A. It has rank 2, so N(A) = tr A = 3. But A∘A has diagonal entries 1 and other entries 1/4, with eigenvalues 3/2, 3/4, 3/4, so N(A∘A) = 9/4. Hence I(N, A) ≤ (9/4)/3 = 3/4 < 1. ∎

The point is that the entrywise product of two rank 2 matrices can have rank 3, and the Ky Fan 2-norm does not see the third eigenvalue.

## Proof of Theorem 3

This follows the authors' proof for the Frobenius norm.

For X, Y ≥ 0 and p ≥ 1, McCarthy's inequality says tr (X + Y)^p ≥ tr X^p + tr Y^p. Let B = Σ b_k v_k v_k\* be a spectral decomposition, and let μ be the minimum of ‖A∘xx\*‖_p over unit vectors x, which exists by compactness. Then

‖A∘B‖_p^p ≥ Σ b_k^p ‖A∘v_k v_k\*‖_p^p ≥ μ^p Σ b_k^p = μ^p ‖B‖_p^p.

So I(‖·‖_p, A) = μ. ∎

McCarthy's inequality is a classical theorem (1967). It is also proved in the Lean file.

## Lean

`lean/HadIdx/Main.lean` (Lean 4.36.0, Mathlib v4.36.0) proves everything above, with no `sorry` and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

| Statement | Theorem |
|---|---|
| Theorem 1 | `HadIdx.index_eq_iff`, `HadIdx.index_of_criterion` |
| Conjecture 1 is false | `HadIdx.conjecture_one_false`, `HadIdx.not_conjecture_one` |
| Conjecture 2 is false | `HadIdx.conjecture_two_false`, `HadIdx.not_conjecture_two` |
| Theorem 3 | `HadIdx.schatten_attained` |
| McCarthy's inequality | `HadIdx.mccarthy` |

The Ky Fan 2-norm is defined there as the maximum of |tr(MW)| over contractions W of rank at most 2, which is Ky Fan's variational formula. The file proves directly that this is a unitarily invariant norm, so Theorem 2 does not depend on that identification.

## Earlier work

No earlier answer to either conjecture was found. We searched GitHub, Zenodo records and the web on 28 December 2026, and looked at the works that OpenAlex lists as citing the paper or its first part.

- C. Cano, I. Mosconi and D. Stojanoff, *Some operator inequalities for unitarily invariant norms* (Rev. Un. Mat. Argentina 46 (2005)), restates the index theory in Section 5 for the spectral and minimal indexes, with the equality criterion for matrices with nonnegative entries. It does not treat either conjecture.
- P. G. Massey, M. A. Ruiz and D. Stojanoff, *The structure of minimizers of the frame potential on fusion frames* (arXiv [0811.3159](https://arxiv.org/abs/0811.3159)), restates the theory in its appendix. It gives attainment at rank one projections for the spectral and Frobenius norms, and the equality criterion for matrices with nonnegative entries.
- G. Corach, A. Maestripieri and D. Stojanoff, *Generalized Schur complements and P-complementable operators* (Linear Algebra Appl., 2003), was not read. The remaining citing works were judged by title.

## Left open

For which unitarily invariant norms is the index always attained at a rank one projection?
