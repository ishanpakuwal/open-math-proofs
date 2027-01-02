# The skewness-of-score identifiability theorem for heteroscedastic symmetric noise fails as printed

**AI-assisted proof (Claude)**

## Source, quoted

Y. Lin, Y. Huang, W. Liu, H. Deng, I. Ng, K. Zhang, M. Gong, Y.-A. Ma, B. Huang, "A Skewness-Based Criterion for Addressing Heteroscedastic Noise in Causal Discovery", ICLR 2025, arXiv 2410.06407. Quotes are from the arXiv source; v1 and v2 agree on every passage below. The OpenReview camera-ready version was not read.

Model (Section 3): "The Heteroscedastic Symmetric Noise Model (HSNM) is defined as X\_i = f\_i(pa(X\_i)) + σ\_i(pa(X\_i)) N\_i, i = 1, …, d, where N\_i is an exogenous noise variable that follows a symmetric distribution with mean zero, i.e., p\_{N\_i}(−n\_i) = p\_{N\_i}(n\_i). The noise terms {N\_i} are jointly independent, and each N\_i is independent of pa(X\_i) when pa(X\_i) ≠ ∅. We assume that p\_X ∈ C¹(ℝ^d, ℝ\_+), and for each i, p\_{N\_i} ∈ C¹(ℝ, ℝ\_+), with f\_i, σ\_i ∈ C¹ and σ\_i ∈ L^∞. Additionally, all partial derivatives ∂\_{x\_j} σ\_i ∈ L^∞. We also assume there exists a constant r > 0 such that inf\_i inf\_x σ\_i(x) ≥ r."

Assumption 1 (Model Restriction): "Denote A(x) = p′\_x(x)/p\_x(x) − σ′(x)/σ(x), B(x) = −f′(x)/σ(x), and C(x) = σ′(x)/σ(x)² [...]. Assume the following inequality holds:
∫ { (A(x) + C(x) p′\_n(u)u/p\_n(u))³ + 3 (B(x) p′\_n(u)/p\_n(u))² (A(x) + C(x) p′\_n(u)u/p\_n(u)) } p\_n(u) p\_x(x) dx du ≠ 0."

Theorem 1: "Let (X, Y) follows the heteroscedastic symmetric noise model given by Eq. (HSNM) [Y = f(X) + σ(X)N]. [...] 1. The score function's component in the Y-coordinate (the effect direction) follows an unskewed distribution: |E[(∂\_y log p(X,Y))³]| = 0. 2. Moreover, under Assumption 1, the score function's component in the X-coordinate (the cause direction) follows a skewed distribution: |E[(∂\_x log p(X,Y))³]| ≠ 0."

Appendix regularity (Assumptions for the proof): p\_n, p\_x ∈ C¹; ∫|p′\_n|³/p\_n² < ∞; ∫|p′\_x|³/p\_x² < ∞; ∫|p′\_n u|³/p\_n² < ∞; ∫|f′|³ p\_x < ∞.

## Result

**Theorem.** Part 2 of Theorem 1 is false as printed. There are HSNMs satisfying every stated condition and Assumption 1 for which E[(∂\_x log p)³] = 0. In these models the reverse direction is also an HSNM, so symmetric heteroscedastic noise is not identifiable in general.

With the coefficient corrected (see below), Assumption 1 is exactly the statement E[(∂\_x log p)³] ≠ 0, so the corrected Theorem 1(2) assumes its own conclusion.

## The family (Arnold–Castillo–Sarabia)

For ν > 1/2 and Q(x, y) > 0 of degree at most 2 in each variable, let p(x, y) ∝ Q(x, y)^{−ν}. These are the classical conditionally specified distributions with Pearson VII (Student-type) conditionals; see Arnold, Castillo and Sarabia, *Conditional Specification of Statistical Models* (Springer, 1999). Write Q = B(x)y² + b(x)y + c(x). Completing the square gives Q = B(x)(y − μ(x))² + D(x) with μ = −b/(2B) and D = c − b²/(4B). So Y = μ(X) + σ(X)N with σ² = D/B, and N independent of X with density ∝ (1 + n²)^{−ν}. The same holds with x and y swapped. Both directions are location-scale models with symmetric noise.

## The counterexample

Take Q(x, y) = 1 + x + x² + y² + 2x²y² and ν = 2.

- **Forward (X → Y).** Q = (1 + 2x²)y² + (1 + x + x²). So f ≡ 0, σ(x)² = (1 + x + x²)/(1 + 2x²), and p\_n(u) = (2/π)(1 + u²)^{−2}.
- **Reverse (Y → X).** Q = (1 + 2y²)(x + 1/(2(1 + 2y²)))² + (1 + y² − 1/(4(1 + 2y²))), with the last term > 0. So X = μ̃(Y) + σ̃(Y)Ñ with Ñ of the same type, independent of Y.
- **The model conditions.** N is symmetric with mean 0 (ν = 2 > 1). σ² lies in [1/4, 2], so σ ∈ L^∞ and σ ≥ 1/2. σ′ is bounded (rational, with degree of the numerator < degree of the denominator). f, σ, p\_x and p\_n are C^∞ and positive. p′\_n/p\_n = −4u/(1 + u²) is bounded, so the two noise integrals are finite. p\_x ∝ σ(x)(1 + x + x²)^{−2} and p′\_x/p\_x is bounded, so ∫|p′\_x|³/p\_x² < ∞. f′ = 0. The joint density is integrable because Q ≥ (1/2)(1 + x²)(1 + y²).
- **Both skewnesses are 0.** p(y | x) is symmetric about μ(x), so ∂\_y log p is odd about μ(x) given x, and E[(∂\_y log p)³] = 0 (this is also their part 1). By the reverse representation, p(x | y) is symmetric about μ̃(y), so likewise E[(∂\_x log p)³] = 0.
- **Assumption 1 holds after rescaling Y.** Replace Y by kY (k > 0). The joint law stays in the family (Q(x, y/k) is still biquadratic), everything above still holds, and A and B (= 0) are unchanged, while the printed C becomes C/k. With w(u) = u p′\_n(u)/p\_n(u) = −4u²/(1 + u²), the Assumption 1 integral is the cubic

  P(k) = a₀ + a₁/k + a₂/k² + a₃/k³,  with a₃ = E[w³] ∫ p\_x C³ dx.

  Here E[w³] = −64 E[sin⁶θ] = −5 under θ with density (2/π)cos²θ (u = tan θ). And p\_x C³ = (σ′/σ)³ (B/D) D^{−2} / Z is rational:

  ∫ p\_x C³ dx = (1/Z) ∫ −(2x² + 2x − 1)³ / (8(2x² + 1)²(x² + x + 1)⁶) dx = (1/Z) · 4π(56√2 − 45√3)/27,

  which is > 0 because (56√2)² = 6272 > 6075 = (45√3)². (The integral was done exactly by sympy in `scripts/a3.py`; the sign check is in Lean.) So a₃ ≠ 0, and P vanishes for at most three values of 1/k. For every other k > 0, the model satisfies Assumption 1 but has E[(∂\_x log p)³] = 0.

Numerically (`scripts/cubic.py`, 30 digits): a₀ = −1.5191, a₁ = −2.1216, a₂ = −0.9826, a₃ = −1.5834 (this matches the exact a₃). At k = 1, P(1) = −6.2067 ≠ 0. The same integral with the corrected coefficient is 0 to 36 digits. A second example with a non-constant location (Q = 1 + x/2 + x² + y² + 2x²y² + xy + x²y/4; `scripts/t2.py`) gives −1.2456 for the printed integral.

## Where the proof slips

In the appendix, ∂\_x log p is computed with u = (y − f(x))/σ(x). Then ∂\_x u = −f′/σ − (y − f)σ′/σ² = −f′/σ − uσ′/σ. The paper writes uσ′/σ² (and C = +σ′/σ²), which is off by a factor of −σ. With C = −σ′/σ, their expansion is exactly E[(∂\_x log p)³], so the corrected Assumption 1 is the conclusion of part 2. Their Proposition (that Assumption 1 holds "generically") is not affected. The family above shows that the non-generic set contains smooth, heavy-tailed models where the criterion cannot decide, because the model fits in both directions.

## Lean

`lean/SkewnessCounterexample.lean` (no sorry; axioms propext, Classical.choice, Quot.sound):
- `complete_square`, `Q_in_y`, `Q_in_x`, `D_x_pos`, `c_pos`: the two-way location-scale factorisation of the example;
- `Q_lower`: the integrability bound;
- `sigma_sq_bounds`: 1/4 ≤ σ² ≤ 2;
- `lead_pos`: 4π(56√2 − 45√3)/27 > 0;
- `cubic_nonzero`, `exists_k`: a cubic in 1/k with non-zero leading coefficient is non-zero for some (all but finitely many) k > 0.

**Lean: Not complete.** By hand or by computer algebra: the two skewnesses are 0 (symmetry of the conditionals under Fubini), the exact value of the rational integral (sympy), the noise moment E[w³] = −5, and the regularity integrals.

## Earlier claims

None found. Searched: GitHub code and issues (2410.06407, "skewness of score", "Cauchy conditionals", "location-scale noise" with "non-identifiable", and conditionally specified plus causal); the He index; all 10 OpenAlex citers, with 2509.12981, 2606.08196, 2602.23602, 2605.26515 and 2511.14441 read on this point. The last of these lists non-identifiable LSNM classes only for Gaussian (Khemakhem et al. 2021), exponential-family (Bodik–Chavez-Demoulin 2025) and uniform or continuous-Bernoulli noise (Sun–Schulte 2023); 2605.26515 calls a classification for heteroscedastic models open. This is not a classification either: it shows one non-identifiable family with Student-type noise.
