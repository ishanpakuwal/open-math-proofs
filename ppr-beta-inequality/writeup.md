# The beta-function inequality for PPR-1v1 stopping (Jain et al., AISTATS 2022) holds

AI-assisted proof (Claude)

**Source.** S. Anand Jain, R. Shah, S. Gupta, D. Mehta, I. Nair, J. Vora, S. Khyalia, S. Das, V. J. Ribeiro, S. Kalyanakrishnan, *PAC Mode Estimation using PPR Martingale Confidence Sequences*, AISTATS 2022, PMLR 151 (arXiv:2109.05047, 2021). Appendix C.2 ends with an inequality that the authors checked by computer for all values up to 200 and conjectured in general. They show that it implies PPR-1v1 always stops no later than PPR-1vr (the last missing piece of their Lemma 2). Catalog entry: 10m-u open-problems-catalog Q950, listed as open on 5 Oct 2026.

## Statement

Let K ≥ 3 and a > b ≥ 1, f ≥ 0 be integers, and put t = a + b + f. Let θ* ∈ (0,1) be defined by

  (θ*/(1−θ*))^{a−b} = a!(t−a)! / (b!(t−b)!).

**Conjecture.** θ*^a (1−θ*)^{t−a} / B(a+1, t−a+1) ≥ (K−1) / (K · 2^{a+b} · B(a+1, b+1)).

## Theorem

The inequality holds, and it is strict. More precisely, let

  G(f) = θ*^a (1−θ*)^{t−a} / B(a+1, t−a+1).

Then G is strictly increasing in f, and G(0) = 1/(2^{a+b} B(a+1, b+1)). So G(f) ≥ G(0) > (K−1)/K · G(0), which is the right-hand side. The inequality therefore holds for every K ≥ 2 and even in the limit K → ∞.

## Proof

Write L₁(θ) = (t+1) C(t,a) θ^a (1−θ)^{t−a} and L₂(θ) = (t+1) C(t,b) θ^b (1−θ)^{t−b}. These are the Beta(a+1, t−a+1) and Beta(b+1, t−b+1) densities, since 1/B(k+1, t−k+1) = (t+1)C(t,k). We have L₁/L₂ = (C(t,a)/C(t,b)) x^{a−b} with x = θ/(1−θ). This ratio is increasing in θ, and θ* is exactly the point where L₁ = L₂. So G(f) = L₁(θ*) = L₂(θ*).

**Step 0: f = 0.** Then t = a+b, the right side of the defining equation is 1, θ* = 1/2, and G(0) = 2^{−(a+b)}/B(a+1, b+1).

**Step 1: where θ* lies.** We show b/t ≤ θ* ≤ a/t and θ* ≤ 1/2. The authors prove the first pair in their Appendix C.2; here is a short version. At x = b/(t−b),

  L₁/L₂ = ∏_{k=b+1}^{a} [(t−k+1)/k] · [b/(t−b)].

Each factor is at most 1, because t−k+1 ≤ t−b and b < k. So L₁ ≤ L₂ there, which gives θ* ≥ b/t. At x = a/(t−a), each factor (t−k+1)a/(k(t−a)) is at least 1, so θ* ≤ a/t.

For θ* ≤ 1/2: we have t/2 − b = (a−b+f)/2 ≥ |a−b−f|/2 = |a − t/2|. Binomial coefficients decrease away from the centre, so C(t,b) ≤ C(t,a). The defining equation reads (θ*/(1−θ*))^{a−b} = C(t,b)/C(t,a) ≤ 1, so θ* ≤ 1/2.

**Step 2: a geometric-mean representation.** For w ∈ [0,1] let m = wa + (1−w)b and

  M_f(w) = max_{0<θ<1} L₁^w L₂^{1−w} = (t+1) C(t,a)^w C(t,b)^{1−w} (m/t)^m (1 − m/t)^{t−m}.

The maximum is at θ = m/t, because L₁^w L₂^{1−w} ∝ θ^m (1−θ)^{t−m}.

- (a) For every w, G(f) ≤ M_f(w). Indeed G(f) = min(L₁, L₂)(θ*) ≤ L₁^w L₂^{1−w}(θ*) ≤ M_f(w).
- (b) Equality holds for w₀ = (tθ* − b)/(a − b). By Step 1, w₀ ∈ [0,1] and m₀ = tθ*. So the maximizer of L₁^{w₀} L₂^{1−w₀} is θ*, where L₁ = L₂ = G(f). Hence G(f) = M_f(w₀).

**Step 3: G(f+1) > G(f).** Let t' = t+1, let θ' be the crossing point for f+1, let w₀ be its weight from Step 2(b) and m = w₀a + (1−w₀)b = t'θ'. By Step 2,

  G(f+1)/G(f) ≥ M_{f+1}(w₀)/M_f(w₀).

Using C(t+1,k)/C(t,k) = (t+1)/(t+1−k) and weighted AM–GM, (t+1−a)^{w₀}(t+1−b)^{1−w₀} ≤ t+1−m. This gives

  M_{f+1}(w₀)/M_f(w₀) ≥ (t+2)/(t+1) · (t+1)/(t+1−m) · t^t (t+1−m)^{t+1−m} / ((t+1)^{t+1} (t−m)^{t−m})
          = (t+2)/(t+1) · (t/(t+1))^t · (1 + 1/y)^y,  with y = t − m.

By Step 1 for f+1, m = t'θ' ≤ (t+1)/2, so y ≥ (t−1)/2. Since (1+1/y)^y increases in y, it suffices to show

  F(t) = ((t−1)/2) log((t+1)/(t−1)) + log((t+2)/(t+1)) − t log(1 + 1/t) > 0  for t ≥ 3.

Here t = a+b+f ≥ 3. Using log((1+x)/(1−x)) ≥ 2x + 2x³/3 with x = 1/t, log(1+x) ≤ x − x²/2 + x³/3, and log(1+x) ≥ x − x²/2, we get

  F(t) ≥ (t² − t − 1)/(2t(t+1)²) − 1/(3t³).

This is positive for t ≥ 3. Indeed, t² − t − 1 ≥ (t+1)²/4 there, because 3t² − 6t − 5 ≥ 4 > 0. So the first term is at least (t+1)²/(8t(t+1)²) = 1/(8t), which exceeds 1/(3t³) because t² ≥ 9 > 8/3.

So G(f+1) > G(f) for all f ≥ 0, and by Step 0, G(f) ≥ G(0) = (K/(K−1)) · RHS > RHS. ∎

## What is proved, what is checked, what stays open

- **Proved by hand:** the conjectured inequality for all integers K ≥ 3, a > b ≥ 1, f ≥ 0. The proof gives the stronger statement that the left side increases with f and never drops below its f = 0 value, which does not depend on K. By the authors' reduction, this completes their claim that PPR-1v1 stops no later than PPR-1vr. That reduction is theirs and was not re-checked here beyond reading it. The inequality is also proved in full in Lean; see the last section.
- **Checked numerically** (`check.py`, 50-digit arithmetic, output in `check_output.txt`): 63,180 cases with 2 ≤ a ≤ 40, 1 ≤ b < a and 0 ≤ f ≤ 80. The script checks the location of θ*, the strict increase of G, the Step 3 lower bound, the original inequality for K = 3 and K → ∞, and F(t) > 0 at sampled t up to 10⁵.
- **Claimed earlier.** DannyExperiments, "A sharp beta-density inequality for PAC mode estimation" ([Zenodo 24572898](https://doi.org/10.5281/zenodo.24572898), 27 November 2026), states a proof with a better constant than the conjecture asks for, and the same consequence for the stopping rules. We read the abstract, not the proof. The proof here was found separately, and the inequality is checked in Lean.

## Lean check

File: [BetaInequality.lean](BetaInequality.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean BetaInequality.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** the whole result. `beta_inequality` is the conjectured inequality in the paper's notation (strict, and for every K ≥ 1), `strictly_increasing` is the increase in f, and `exists_unique_theta` shows that θ* exists and is unique.
- **Assumed:** nothing beyond Mathlib.
- **By hand only:** nothing in the inequality. The authors' reduction from their stopping-time claim to this inequality is theirs and is not formalised.
