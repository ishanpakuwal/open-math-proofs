# Raising a nonnegative correlation can lower the variance of a Gaussian maximum

**AI-assisted proof (Claude)**

## Question

C.-H. Huang, "Nonsymmetric examples for Gaussian correlation inequalities", Statist. Probab. Lett. 200 (2023) 109885, [arXiv:2110.11641](https://arxiv.org/abs/2110.11641). Let X, Y be centred Gaussian vectors in ℝᴺ with unit variances and N ≥ 3 (Assumption 1). Let M\_N(x) = max\_i x\_i, S\_N(x) = Σ\_k e^{βx\_k} and p\_i = e^{βx\_i}/S\_N.

- Problem 1: under what condition is Var(M\_N(Y)) ≥ Var(M\_N(X))?
- The paper proves (its Theorem 2), for N ≥ 3, i ≠ j and β > 0, that Cov(log S\_N(G), p\_i(G) p\_j(G)) ≤ 0 for a standard Gaussian G. This is its inequality (inequality\_iid).
- Conjecture 1, verbatim: "Under Assumption 1, σ^Y\_{i,j} ≥ σ^X\_{i,j} ≥ 0 is a sufficient condition for (inequality\_iid)." It is stated for every β > 0, with G replaced by the Gaussian vectors on the path between X and Y.
- The paper continues: "If Conjecture 1 were true, … σ^Y\_{i,j} ≥ σ^X\_{i,j} ≥ 0, ∀ i ≠ j is a sufficient condition for Problem 1."

## Result

That sufficient condition is false already for N = 3, so Conjecture 1 is false too. The reason is an exact formula.

**Theorem 1 (triangle formula).** Let Z₁, Z₂, Z₃ be centred Gaussians with unit variances and correlations ρ\_ij. Regard them as unit vectors z\_i, so that |z\_i − z\_j| = d\_ij = √(2(1 − ρ\_ij)). Let P and A be the perimeter and area of the triangle z₁z₂z₃. Then

  E max Z = P/(2√(2π)),  E (max Z)² = 1 + A/π,  so  Var(max Z) = 1 + A/π − P²/(8π).

**Theorem 2 (counterexample).** Take ρ₁₃ = 1/2 and ρ₂₃ = 7/8, so the sides are a = 1 and b = 1/2.
- X: ρ₁₂ = 41/50, side c = 3/5.
- Y: ρ₁₂ = 679/800, side c = 11/20.

Both correlation matrices are positive definite: their determinants are 1179/40000 and 4259/640000. Every off-diagonal entry is nonnegative and Σ\_Y ≥ Σ\_X entrywise. Yet

  Var(max Y) = 0.858233193298252… < Var(max X) = 0.860815860914183…

By Theorem 1 the claim is 8A\_Y − P\_Y² < 8A\_X − P\_X². With 16A² = 2Σa²b² − Σa⁴ this reads
  √(16359/160000)·2 − (41/20)² < √(2079/10000)·2 − (21/10)²,
that is, −3.5629… < −3.4981…. This inequality is checked in Lean.

**Theorem 3 (it always happens near the edge).** Fix ρ₁₃ ≠ ρ₂₃ in [0, 1), so the sides a ≠ b are at most √2, and let C be the angle opposite c = d₁₂. Then:
- dVar/dc = (1/π)(dA/dc − P/4), with dA/dc = (c/2) cot C.
- So Var(max) falls as ρ₁₂ rises exactly when 2c·cot C > P.
- As ρ₁₂ rises to its largest allowed value 1 − (a − b)²/2, which lies in [0, 1), the side c falls to |a − b| > 0. The triangle flattens, C → 0 and cot C → ∞.

So for every such pair the variance of the maximum strictly decreases in ρ₁₂ on an interval that ends at the edge of the positive-semidefinite range. If a = b (equal correlations with Z₃), put s = c/(2a). Then 2c·cot C − P = 2a(1 − 2s²)/√(1 − s²) − 2a − 2as = −2as + O(s²) < 0 as c → 0, so the variance rises at that edge, as it does in the exchangeable case.

**Corollary (Conjecture 1 is false).** Suppose Conjecture 1 held for every β > 0. The paper's interpolation identity (VarDiff\_03) with (VarDiff\_04) would give Var(Q\_β(Y)) ≥ Var(Q\_β(X)) for every β, where Q\_β = β⁻¹ log S\_N. Since M ≤ Q\_β ≤ M + (log 3)/β, letting β → ∞ gives Var(max Y) ≥ Var(max X), which Theorem 2 contradicts. So for some β > 0 and some Gaussian vector on the path, the covariance is positive.

*Remark, not part of the proof.* Monte Carlo also finds a positive covariance directly, in the setting of the paper's own Theorem 3: σ₁₂ = 0.5, other correlations 0, β = 0.5, (i, j) = (1, 2) gives Cov(log S₃, p₁p₂) = +0.00221 ± 0.00001 (`scripts/c.py`). The paper's Theorem 3 is not affected: it uses only the β → ∞ limit of one term.

## Proof of Theorem 1 (by hand)

**Mean.** The distribution of Z is symmetric, so E max = −E min. Also max − min = ½Σ\_{i<j}|Z\_i − Z\_j| and E|Z\_i − Z\_j| = d\_ij√(2/π). Hence E max = ¼Σ d\_ij √(2/π) = P/(2√(2π)). This is also Sudakov's formula V₁(T) = √(2π) E sup\_T, because V₁ of a planar triangle is P/2.

**Second moment.** Write E M² = Σ\_i E[Z\_i · M 1\_{A\_i}], where A\_i = {Z\_i is the largest}, and apply Gaussian integration by parts, E[Z\_i g(Z)] = Σ\_k ρ\_ik E[∂\_k g]. This holds in the distributional sense; it can be made rigorous by replacing M with the smooth Q\_β and letting β → ∞.
- The part ∂\_k M · 1\_{A\_i} = 1\_{A\_k} 1\_{A\_i} gives Σ\_i P(A\_i) = 1.
- The boundary parts come from M ∂\_k 1\_{A\_i}. They are supported on ties. For the tie {i, j}, with k the third index, the terms from i and from j add up to 2(1 − ρ\_ij) = d² times E[M δ(Z\_i − Z\_j) 1(Z\_i > Z\_k)].
- That expectation equals f\_{Z\_i−Z\_j}(0) · E[t 1(t > Z\_k) | Z\_i = Z\_j], where f(0) = 1/(√(2π) d).
- Given Z\_i = Z\_j, the common value t is the projection of G onto m = (z\_i + z\_j)/2, because m ⟂ z\_i − z\_j. Hence E[t 1(t − Z\_k > 0) | tie] = Cov(t, t − Z\_k)/(√(2π) sd(t − Z\_k)).
- Here Cov(t, t − Z\_k) = m·(m − z\_k) = (a² + b² − d²)/4, where a and b are the two sides at z\_k, and sd(t − Z\_k) is the distance from z\_k to the line z\_iz\_j, the altitude h = 2A/d.
- So the tie {i, j} contributes d²(a² + b² − d²)/(16πA).
- Summing over the three ties gives 2Σa²b² − Σa⁴ = 16A² (Heron's formula), so the total is A/π. The degenerate case A = 0 follows by continuity.

**Checks.**
- The i.i.d. case gives A = √3/2, so E M² = 1 + √3/(2π) and Var = 0.5594672…, the known values.
- An independent exact formula (`scripts/exact.py`: quadrant moments of a bivariate normal, with arcsin) agrees with Theorem 1 to 10⁻⁴⁹ on 200 random correlation matrices, some with negative correlations (`scripts/tri.py`). It also agrees on both matrices of Theorem 2 to 30 digits (`scripts/check.py`).
- Monte Carlo with common random numbers agrees (`scripts/final.py`, for an earlier example).

## Lean

`lean/TriangleVariance.lean`, Lean 4.36 + Mathlib, standard axioms (propext, Classical.choice, Quot.sound). It contains:
- `GVM.main`: 8A\_Y − P\_Y² < 8A\_X − P\_X² for the two triangles of Theorem 2;
- `GVM.tie_sum`: the Heron identity Σ d²(a² + b² − d²) = 16A² used in the proof;
- the side lengths computed from the correlations (`side_*`);
- positive definiteness (`posdef_X`, `posdef_Y`) and the ordering of the correlations (`corr_order`).

Not in Lean: the Gaussian formula of Theorem 1 (by hand, above), the Corollary, and Theorem 3. **Lean: not complete.**

## Earlier claims

**The formula.** The mean is Sudakov's (1976) formula for a triangle. We did not find E[(max)²] = 1 + A/π stated anywhere for three correlated normals, nor the variance formula. It looks like a special case of Tsirelson's and Vitale's links between Gaussian suprema and intrinsic volumes: expanding Vitale's Wills-functional identity (Ann. Probab. 1996) to second order in a scale factor appears to give it. We credit that line of work and do not claim the formula as new.

**The counterexample.** We found no earlier counterexample to Huang's Conjecture 1, and no statement that raising a nonnegative correlation can lower Var(max). Searched:
- OpenAlex title, topic and full-text searches;
- the only citer of the paper, Di Crescenzo–Pisano–Psarrakos (Adv. Appl. Probab. 2025), which we could NOT read;
- GitHub issue, code and README searches (arXiv id, title, surname);
- KAVentures/conjectures, statopia/established-results and He's index;
- DataCite; web searches;
- our own results.

## What this does not say

Var(max) still increases with the correlation for exchangeable vectors and in the paper's one-correlation setting (its Theorem 3, also checked by Theorem 1). Which condition is sufficient for Problem 1 remains open. For N = 3, Theorem 1 gives an exact local criterion.
