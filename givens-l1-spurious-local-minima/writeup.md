# The entrywise ℓ1 norm on O(d) has spurious local minima

**AI-assisted proof (Claude)**

**Source.** T. Frerix and J. Bruna, "Approximating orthogonal matrices with effective Givens factorization", ICML 2019 (PMLR 97), arXiv 1905.05796, Section 6. They minimise f(U) = d⁻¹‖U‖₁ = d⁻¹ Σ|U_ij| over the orthogonal group O(d) by greedy Givens coordinate descent; the global minima are the signed permutation matrices (f = 1). After Proposition 1 they write: "this result does not exclude the possibility that f has spurious local minima at matrices U with the above special sparsity pattern. In fact, we conjecture that the landscape of f does have spurious local minima."

**Answer: yes, for every d ≥ 7. For d ≤ 3 there are none.**

## Theorem

Let r = (1, −1, −1, 0, −1, 0, 0) and let W be the 7 × 7 circulant matrix with first row r, W_ij = r_{(j−i) mod 7}. Then WWᵀ = 4I, so U₇ = W/2 ∈ O(7), with ‖U₇‖₁ = 14. For every d ≥ 7, U = U₇ ⊕ I_{d−7} is a strict local minimum of ‖·‖₁ on O(d), with ‖U‖₁ = d + 7, while the global minimum is d.

## Proof

Write Z for the zero positions of U and S = sign(U) (entries 0, ±1). A neighbourhood of U in O(d) is {e^Ω U : Ω skew, ‖Ω‖ small}; ‖·‖ is the operator norm.

1. **Exact first-order part.** If ‖Ω‖ < 1/2, then |(ΩU)_ab| ≤ ‖Ω‖ < 1/2 ≤ |U_ab| at every nonzero entry, so no sign changes and
   ‖U + ΩU‖₁ = ‖U‖₁ + ⟨S, ΩU⟩ + Σ_{(a,b)∈Z} |(ΩU)_ab|.
   Here ⟨S, ΩU⟩ = tr(Ω U Sᵀ) and U Sᵀ = diag(WWᵀ/2, I) = diag(2I₇, I_{d−7}) is symmetric, so ⟨S, ΩU⟩ = 0 for skew Ω.
2. **The zero entries see every direction.** Let L(Ω) = ((ΩU)_ab)_{(a,b)∈Z}, a linear map on skew matrices. L is injective:
   - Write Ω = [[Ω₁₁, Ω₁₂], [−Ω₁₂ᵀ, Ω₂₂]] in blocks 7 + (d − 7). The (1,2) block of ΩU is Ω₁₂, and all those positions are zeros of U, so L(Ω) = 0 forces Ω₁₂ = 0. The (2,2) block is Ω₂₂, whose off-diagonal positions are zeros of U, so Ω₂₂ = 0.
   - For the 7 × 7 block: W has 21 zeros and skew 7 × 7 matrices form a 21-dimensional space. The 21 × 21 integer matrix of Ω₁₁ ↦ (Ω₁₁W)_Z has determinant −65536 ≠ 0 (exact computation, `code/exact.py`). So Ω₁₁ = 0.
   Hence c := min{‖L(Ω)‖₁ : ‖Ω‖ = 1} > 0. (An LP computation, `code/strict.py`, gives Σ_Z |(ΩU)_ab| ≥ 2 max_ij |Ω_ij| for d = 7, 8, 9.)
3. **Remainder.** For ‖Ω‖ ≤ 1, ‖e^Ω − I − Ω‖ ≤ ‖Ω‖², so ‖e^Ω U − U − ΩU‖₁ ≤ d^{3/2} ‖Ω‖².
4. **Conclusion.** For 0 < ‖Ω‖ < min(1/2, c/(2d^{3/2})),
   ‖e^Ω U‖₁ ≥ ‖U + ΩU‖₁ − d^{3/2}‖Ω‖² ≥ ‖U‖₁ + c‖Ω‖ − d^{3/2}‖Ω‖² > ‖U‖₁. ∎

**Consequence for the method.** Greedy Givens coordinate descent (Algorithm 1) started at U cannot move, because every Givens rotation increases f. The same holds near U: from small random perturbations of U₇, the descent stalls at f ≈ 14.0003 to 14.0008 instead of reaching 7. From random Haar starts (d = 3 to 6, several hundred runs) the descent always reached a signed permutation, so the bad basins are small.

## Small dimensions

- **d ≤ 3: no spurious local minima.** At a local minimum no two rows (or columns) have the same support. Along the Givens rotation of rows i, j, the function is strictly concave between kinks, and without a column where exactly one of the two entries vanishes it has no kink at 0. This is the paper's remark after Proposition 1. Two orthogonal rows cannot share exactly one column. In d = 3 the only row-support patterns that are pairwise distinct and overlap in 0 or ≥ 2 columns are those of permutation matrices. So every local minimum is a signed permutation.
- **d = 4, 5, 6: open here.** The natural candidate, the 4 × 4 conference matrix C/√3, satisfies every Givens condition and is first-order stationary, but f decreases to second order along a non-Givens direction (numerics, ratio −6.9 t²). So it is not a local minimum. Among weighing matrices W(n, k)/√k the count condition n(n − k) ≥ n(n − 1)/2 needs k ≤ (n + 1)/2; W(7, 4) is the smallest with distinct row supports.

## Remarks

- For any weighing matrix W(n, k), the point W/√k is first-order stationary with zero linear part. It is a strict local minimum as soon as the map Ω ↦ (ΩW)_Z is injective on skew matrices.
- Related, but a different problem: Banica–Nechita's "almost Hadamard" matrices are local maxima of ‖·‖₁ on O(N). D. Jin (arXiv 2607.12431, 2026) shows that ‖·‖₄⁴ has no spurious local maxima on O(r). By contrast, the ℓ1 minimisation studied here does have spurious local minima.

## Earlier claims

We found no earlier proof.

- OpenAlex lists 27 works citing the paper; none studies the landscape of f. Read: Jin 2607.12431 (ℓ4 maxima only), Banica–Nechita 1211.2669 (local maxima of the p-norm for p < 2, minima for p > 2; not ℓ1 minima), and the TeX of Yuan 2304.03641, Ma et al. 2404.04316 and Kerenidis–Prakash 2202.00054.
- The PMLR version (Proceedings of ICML 2019, pp. 1993–2001) and the NSF public-access copy state the same conjecture sentence and give no example. arXiv has only v1. No thesis by T. Frerix treating the question was found.
- GitHub code, issue and README searches (the arXiv id, the authors, "weighing matrix" with local minima, "spurious local minima" with Givens) found only bibliography lists and unrelated uses.

## Lean

lean/L1Spurious.lean (477 lines, 36 theorems, Lean 4.36 with Mathlib) proves the theorem in full. It uses only the standard axioms (propext, Classical.choice, Quot.sound) and contains no sorry.

- `L1O.main`: for every d ≥ 7 there is Q : Matrix (Fin d) (Fin d) ℝ with QQᵀ = 1 and ‖Q‖₁ = d + 7, and some δ > 0 such that every orthogonal V with |V_ij − Q_ij| < δ for all i, j and V ≠ Q has ‖Q‖₁ < ‖V‖₁. Also ‖V‖₁ ≥ d for every orthogonal V, and ‖I‖₁ = d.
- `L1O.strict_local_min`: the same statement on Fin 7 ⊕ Fin m, with δ = 1/(11(7+m)⁵).
- `L1O.global_min`: the global minimum, in any finite dimension.
- `L1O.block_bound` and `L1O.skew_bound`: the entries of a skew Ω are at most 11/2 times the ℓ1 mass of ΩU on the zero entries of U.

The neighbourhood is taken in O(d) itself, with no exponential map: X = VUᵀ − I satisfies X + Xᵀ = −XXᵀ, and it splits into a skew part plus a quadratic symmetric part.
