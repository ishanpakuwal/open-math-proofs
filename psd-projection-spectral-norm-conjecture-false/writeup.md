# The Goulart–Nakatsukasa–Rontsis spectral-norm conjecture is false

**AI-assisted proof (Claude)**

## The question
P. Goulart, Y. Nakatsukasa and N. Rontsis, *Accuracy of approximate projection to the semidefinite cone*, Linear Algebra Appl. 594 (2020) 177–192 ([arXiv:1908.01606](https://arxiv.org/abs/1908.01606), v1 and v2), prove gap-free Frobenius-norm bounds for an approximate projection V̂Λ̂V̂ᵀ of a symmetric A onto the PSD cone. Here V̂ is n×k with orthonormal columns, Λ̂ = V̂ᵀAV̂, R = AV̂ − V̂Λ̂, and Π₊ is the projection onto the PSD cone. In the spectral-norm section the paper notes that the nearest PSD matrix in the 2-norm is not unique and fixes Π₊(A) = V₊Λ₊V₊ᵀ, the positive part of A (which is also the Frobenius projection). For the spectral norm they write (both arXiv versions):

> "based on experimental evidence we conjecture that, when V̂ᵀAV̂ ⪰ 0, we have ‖V̂Λ̂V̂ᵀ − Π₊(A)‖₂² ≤ δ‖R‖₂² for a "small" constant δ, perhaps δ = 2."

Their own example shows δ > 1 (ratio² ≈ 1.0935).

The literal statement fails trivially: take R = 0 and let A have positive eigenvalues outside the range of V̂. So we refute the strongest intended reading. That reading assumes Λ̂ ≻ 0 **and** V̂⊥ᵀAV̂⊥ ⪯ 0, which is the situation of their main theorem with no positive part left over.

## Result
**No size-independent constant works.** In dimension 2n there are matrices satisfying both assumptions with

‖V̂Λ̂V̂ᵀ − Π₊(A)‖₂ / ‖R‖₂ ≥ (ln(n+1) − 1)/π − o(1),

so δ must grow at least like (ln n/π)². Lean checks both parts: for every real δ there is an instance with ‖V̂Λ̂V̂ᵀ − Π₊(A)‖₂² > δ‖R‖₂² (with a weaker explicit rate), and **δ = 2 fails** already for an explicit 14×14 instance with ratio² > 2.128.

## Construction (exact, no perturbation theory)
Let p ∈ ℝᵏ and q ∈ ℝᵐ be positive, with P = diag p and Q = diag q, and let Y be m×k. Put U = [I; Y] and W = [−Yᵀ; I], so WᵀU = 0. Define

Z = U P Uᵀ,  N′ = W Q Wᵀ,  A = Z − N′.

Then Z ⪰ 0, N′ ⪰ 0 and ZN′ = UP(WᵀU)ᵀQWᵀ = 0. Two PSD matrices with ZN′ = 0 commute and have orthogonal ranges, so A = Z − N′ is exactly the split of A into its positive and negative parts: **Z = V₊Λ₊V₊ᵀ = Π₊(A)**, the paper's definition. As a check that needs no eigenvectors: for every PSD S, tr(N′S) ≥ 0 and tr(N′Z) = 0, so
‖A − S‖\_F² = ‖A − Z‖\_F² + ‖Z − S‖\_F² + 2tr(N′S) ≥ ‖A − Z‖\_F² + ‖Z − S‖\_F²,
and Z is also the Frobenius projection.

With V̂ = the first k coordinates:
- Λ̂ = P − YᵀQY and V̂⊥ᵀAV̂⊥ = YPYᵀ − Q. Both have the required signs when Y is small.
- R = [0; YP + QY].
- V̂Λ̂V̂ᵀ − Π₊(A) = −[[YᵀQY, PYᵀ],[YP, YPYᵀ]].

Choose Y\_{ji} = ε x\_{ji}/(p\_i + q\_j). Then R = [0; εX], so ‖R‖ = ε‖X‖. The off-diagonal block of the error is ε(M∘X) with M\_{ji} = p\_i/(p\_i+q\_j).

Test the error with (a, b). The quadratic form of the negated error is
aᵀYᵀQYa + 2bᵀYPa + bᵀYPYᵀb ≥ 2bᵀYPa.
So ‖error‖·(|a|² + |b|²) ≥ 2ε·bᵀ(M∘X)a, which gives

**ratio ≥ ‖M∘X‖ / ‖X‖** exactly, for every instance. The diagonal second-order terms only help.

## Why the ratio is unbounded
Take p\_i = K^{2(n−i)+1} and q\_j = K^{2(n−j)}. As K → ∞, M tends entrywise to the 0/1 triangular pattern (1 when i ≤ j). For fixed n, ‖M∘X‖ then tends to the norm of the triangular truncation of X.

Let H\_{ji} = 1/(j − i) for j ≠ i and 0 on the diagonal. Hilbert's inequality gives ‖H‖ ≤ π. Index rows and columns by 0, …, n−1. On the all-ones vector, the truncated matrix has row j equal to Σ\_{i<j} 1/(j−i) = h\_j, the j-th harmonic number. So its norm is at least (Σ\_j h\_j²/n)^{1/2} ≥ (1/n)Σ\_{j<n} h\_j = h\_n − 1 ≥ ln(n+1) − 1.

So sup ratio ≥ (ln(n+1) − 1)/π − o(1). This is the classical mechanism by which |x| fails to be operator-Lipschitz (Kato, Davies), here realised inside the structured class of the conjecture. Classical log n estimates for the absolute value suggest that order log n is also an upper bound; we have not checked this in detail.

**How Lean does it.** Lean uses X = Hᵀ/π on indices 0, …, n−1 with n = 2N, K = n², ε = 1/(2n) and the all-ones test vectors. The bound ‖H‖ ≤ π is proved from scratch. Put C\_a(θ) = Σ\_k a\_k cos kθ and S\_a(θ) = Σ\_k a\_k sin kθ. Since ∫₀^{2π}(π−θ) sin mθ dθ = 2π/m for m ≠ 0, one has ∫₀^{2π}(π−θ)(S\_b C\_a − C\_b S\_a) dθ = 2π·bᵀHa. With |π−θ| ≤ π, the pointwise bound 2|xy − zw| ≤ x²+y²+z²+w² and ∫₀^{2π}(C\_a² + S\_a²) = 2π|a|² (orthogonality), this gives 2|bᵀHa| ≤ π(|a|² + |b|²), i.e. ‖H‖ ≤ π. Each entry of M is within 1/K of the 0/1 pattern, so the all-ones test gives ‖error‖ ≥ ε(h\_N/(2π) − 1) while ‖R‖ ≤ ε; h\_N ≥ ln(N+1) (Mathlib) finishes.

Numerically, the best ‖M∘X‖/‖X‖ in the limit equals the triangular-truncation norm: 1.253 (n = 3), 1.474 (n = 7), 1.686 (n = 16), 1.896 (n = 32). These are exact SDP values.

## Lean
File: `lean/GoulartNakatsukasaRontsis.lean` (901 lines). It uses only the standard axioms (propext, Classical.choice, Quot.sound), with no sorry and no native\_decide; it compiles in about 17 s on Mathlib (lean4 v4.36.0). Both main theorems state the assumptions and conclusion in full, with Mathlib's l2 operator norm for ‖·‖₂.

**`GNR.gnr_no_constant` (the headline).** For every real δ there are n, positive p, q and Y such that, for A = A(p, q, Y) and V̂ the first n coordinates:
- Λ̂ ≻ 0 and V̂⊥ᵀAV̂⊥ ≺ 0;
- A = Z − N′ with Z ⪰ 0, N′ ⪰ 0 and ZN′ = 0 (so Z is the positive part of A), and Z is the Frobenius projection;
- ‖V̂Λ̂V̂ᵀ − Z‖₂² > δ‖AV̂ − V̂Λ̂‖₂².

**`GNR.gnr_spectral_conjecture_false` (δ = 2, explicit).** k = m = 7, p\_i = 100^{2(6−i)+1}, q\_j = 100^{2(6−j)}, ε = 1/4, X = (1/48245)·(integer matrix), an exactly orthogonal rational matrix (a Cayley transform) listed in the file, and test vectors with 3-decimal entries. Lean proves Λ̂ ≻ 0, V̂⊥ᵀAV̂⊥ ≺ 0, the Frobenius-projection property of Z, ‖R‖₂ ≤ 1/4 and 2‖R‖₂² < ‖V̂Λ̂V̂ᵀ − Z‖₂².

The structural lemmas hold for general p, q, Y (`projection`, `Z_mul_Nn`, `Nn_posSemidef`, `negE_quad`, `E_lower`, `R_upper`, `R_upper'`, `Lam_posDef`, `D_negDef`), and `Hil.hilbert_bil` is the finite Hilbert inequality 2|bᵀ(H/π)a| ≤ |a|² + |b|².

**Not in Lean:** the sharp rate (ln(n+1) − 1)/π; Lean proves the weaker rate h\_N/(2π) − 1 with n = 2N, which is enough for "no constant works". The equality Z = V₊Λ₊V₊ᵀ is stated in Lean through A = Z − N′, Z, N′ ⪰ 0, ZN′ = 0, not through an eigendecomposition.

## Earlier claims
We searched on 2 Jan 2027:
- GitHub issues, code and README search for 1908.01606, the authors, and topic words ("semidefinite cone", "triangular truncation").
- All 7 OpenAlex citers, with full text read for 4 of them. Jones–Anderson (LAA 2026, arXiv 2410.19208) note only that the PSD projection is not non-expansive in the spectral norm and quote a general bound; they do not treat the conjecture. Rontsis–Goulart–Nakatsukasa (arXiv 1912.02767) use only the Frobenius corollary.
- He's preprint index, isitsolved/journal and a web search.

None of these settles the conjecture. Not read: Rontsis's 2019 Oxford thesis and the journal text itself. We could not open either. The two arXiv versions carry the same sentence.
