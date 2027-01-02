# Bounded η-mixing does not bound the sum of φ-mixing coefficients (Kontorovich's conjecture is false)

**AI-assisted proof (Claude)**

## The conjecture

L. Kontorovich, *Constructing processes with prescribed mixing coefficients*, Statist. Probab. Lett. 78 (2008) 2910–2915, arXiv:0711.0986 (one version). For a probability measure μ on 𝒳ⁿ (𝒳 finite) the paper uses η-mixing coefficients

  η̄\_ij = max\_{y ∈ 𝒳^{i−1}, w, w′ ∈ 𝒳} ‖ℒ(X\_j^n | X\_1^i = yw) − ℒ(X\_j^n | X\_1^i = yw′)‖\_TV,  1 ≤ i < j ≤ n,

and the usual φ-mixing coefficients φ\_k = sup\_i sup{ |P(B|A) − P(B)| : A ∈ σ(X\_1^i), B ∈ σ(X\_{i+k}^n), P(A) > 0 } (definition as in Kontorovich–Ramanan, math/0610427, Sec. on φ-mixing). It recalls Samson's bound η̄\_ij ≤ 2φ\_{j−i} and says:

> and conjectured in [Kontorovich, PhD thesis 2007] that (1/2) Σ\_{i=1}^{n−1} φ\_i ≤ 1 + max\_{1≤i<n} Σ\_{j=i+1}^n η̄\_ij; the latter remains open.

(The right side is 1 + ‖Δ‖\_∞, the row-sum norm of the η-mixing matrix that drives the concentration bounds.) Kontorovich–Ramanan also wrote that they could obtain no nontrivial implication between η-mixing and φ-mixing.

## Result

**Theorem 1 (no bound of any kind).** For every m ≥ 1600 there is a measure on {0,1}^{2m} with

  max\_i Σ\_{j>i} η̄\_ij ≤ 40·√(8/3) < 66  but  Σ\_k φ\_k ≥ 0.44 m.

So no inequality Σ\_k φ\_k ≤ F(‖Δ‖\_∞) can hold for any function F, and bounded η-mixing row sums do not imply summable φ-mixing coefficients. In particular the conjectured inequality fails for all large n.

**Theorem 2 (a concrete counterexample, n = 32).** Let X\_1, …, X\_16 be independent fair bits, S = X\_1 + … + X\_16, and given X\_1^16 let X\_17, …, X\_32 be independent Bernoulli((S + 8)/32). Then

  (1/2) Σ\_{k=1}^{31} φ\_k ≥ 4.1463… > 3.4842… = 1 + max\_i Σ\_{j>i} η̄\_ij.

Both numbers are exact rationals computed in integer arithmetic (`exact_check.py`): the right side is computed exactly, the left side is a lower bound.

## Proof

Model μ\_{a,b,γ} (0 < γ ≤ 1/2): X\_1, …, X\_a are independent fair bits, S = Σ\_{m≤a} X\_m, and given X\_1^a the bits X\_{a+1}, …, X\_{a+b} are i.i.d. Bernoulli(p(S)) with p(s) = 1/2 + γ(s − a/2)/a ∈ [1/4, 3/4]. Theorem 2 is a = b = 16, γ = 1/2.

**Rows i > a vanish.** X\_1^i contains all of X\_1^a, and given X\_1^a the remaining bits are i.i.d. and independent of X\_i, so ℒ(X\_j^n | X\_1^i = yw) does not depend on w: η̄\_ij = 0.

**Rows i ≤ a are small.** Given X\_1^i = yw, the bits X\_{i+1}, …, X\_a are fair and independent of w. Couple them identically for w and w′; then S differs by at most 1, and only the law of the second half changes. By joint convexity of total variation and Pinsker,

  η̄\_ij ≤ sup\_s ‖Bern(p(s))^{⊗b} − Bern(p(s+1))^{⊗b}‖\_TV ≤ √(b·χ²/2) ≤ √(b·(γ/a)²·(16/3)/2) = γ√(8b/3)/a,

using kl ≤ χ² = (Δp)²/(p(1−p)) and p(1−p) ≥ 3/16. Hence max\_i Σ\_{j>i} η̄\_ij ≤ (a + b)·γ√(8b/3)/a.

**φ\_k is large.** Take i = a, A = {S = 0} ∈ σ(X\_1^a) and the block X\_{a+k}^n of length L = b − k + 1 with count U. Then φ\_k ≥ ‖ℒ(U | S = 0) − ℒ(U)‖\_TV. Use the event {U ≤ τ}, τ = L(1/2 − γ/4), and Chebyshev (variances ≤ L/4, Var S = a/4):
- P(U > τ | S = 0) ≤ 4/(Lγ²), because the mean is L(1/2 − γ/2);
- P(U ≤ τ) ≤ P(S ≤ 3a/8) + sup\_{s > 3a/8} P(U ≤ τ | S = s) ≤ 16/a + 16/(Lγ²), because p(s) > 1/2 − γ/8 there.

So φ\_k ≥ 1 − 20/(Lγ²) − 16/a.

**Proof of Theorem 1.** Take a = b = m and γ = 20/√m (so γ ≤ 1/2 when m ≥ 1600).
- Rows: (2m)·(20/√m)·√(8m/3)/m = 40√(8/3) ≈ 65.3.
- For k ≤ m/2 we have L ≥ m/2, so 20/(Lγ²) ≤ 1/10 and φ\_k ≥ 0.9 − 16/m ≥ 0.89. Hence Σ\_k φ\_k ≥ 0.89·m/2 ≥ 0.44 m. ∎

**Proof of Theorem 2.** Here the same quantities are evaluated exactly rather than bounded.
- η̄\_ij: both conditional laws are exchangeable within the remaining first-half bits and within the second-half bits. So their total variation equals that of the pair of counts, and the maximum over y depends only on the number of ones in y.
- φ\_k: bounded below by the largest total variation between ℒ(X\_{16+k}^{32} | S = s) and ℒ(X\_{16+k}^{32}), over s.

In floating point the conjecture first fails at n = 24, where the margin is small (`float_scan.py`). At n = 32 the margin is 0.66, and it grows linearly in n.

## Remarks

- Samson's inequality η̄\_ij ≤ 2φ\_{j−i} shows that summable φ implies bounded ‖Δ‖\_∞. Theorem 1 shows that the converse fails badly, which answers the "no nontrivial implication" remark of Kontorovich–Ramanan in one direction.
- The counterexample is a mixture: a hidden variable S is fed weakly (effect γ/a per bit) into many later coordinates. Each single past coordinate barely moves the future, so η̄ is small. The past as a whole, through the event {S = 0}, moves the long future block almost deterministically, so φ\_k is large.

## Status

- Theorem 1, in a version with other constants, is complete in Lean: `lean/EtaPhiMixing.lean` (Lean 4.36, Mathlib), no sorry, no warnings, standard axioms only (propext, Classical.choice, Quot.sound).
  - `KM.main`: for every C there are n, a finite probability space (Ω, P) with P > 0 everywhere and bits X\_1, …, X\_n on it, with Σ\_{j=i+1}^{n} η̄\_ij ≤ 132 for every row i and Σ\_{k=1}^{n−1} φ\_k ≥ C.
  - `KM.conjecture_false`: the same with 1 + Σ\_{j>i} η̄\_ij < (1/2) Σ\_{k=1}^{n−1} φ\_k for every i.
  - Definitions in the file: conditional probabilities are ratios of finite sums. η̄\_ij is the supremum of |P(B | X\_1^i = yw) − P(B | X\_1^i = yw′)| over all y, w, w′ and all events B determined by X\_j, …, X\_n (total variation as a supremum over events). Cylinders of probability zero are allowed and give ratio 0; this can only make η̄ larger, and in the model every cylinder has positive probability. φ\_k is the supremum of |P(B | A) − P(B)| over i, events A determined by X\_1^i with P(A) > 0, and B determined by X\_{i+k}^n.
  - The Lean model is the one above with a = b = N², γ = 20/N, N ≥ 40. Rows i ≤ a use a flip of coordinate i (an involution that swaps the two cylinders) and a Cauchy–Schwarz χ² bound instead of Pinsker. Rows i > a vanish by the same flip, which rescales the measure by a constant. For φ\_k the file uses the same events but replaces the Chebyshev bound on S by the symmetry S ↦ a − S, which gives P(S < a/2) ≤ 1/2 and φ\_k ≥ 1/2 − 8/(Lγ²); summing over k ≤ N gives Σφ\_k ≥ 2N/5.
- The sharper constants of Theorem 1 (66 and 0.44 m) and the n = 32 example (Theorem 2) are by hand and by exact integer arithmetic, not in Lean.

## Search for earlier claims (2 Jan 2027)

- One OpenAlex citer of the SPL paper: Kontorovich–Brockwell SLLN, arXiv 0807.4665, which has no such statement. The conjecture is not revisited in Kontorovich–Ramanan math/0610427 or 0711.0987.
- GitHub code search for the id, for "Kontorovich" "eta-mixing", README and issue searches: no claims.
- He catalogue: only an unrelated φ-mixing record. OpenAlex and WebSearch found no later paper. The most recent related paper seen, 2609.26232 (estimation of φ-mixing sums), is silent.
- Not read: Kontorovich's CMU PhD thesis (2007), where the conjecture is stated.
