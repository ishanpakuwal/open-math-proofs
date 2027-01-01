# The GS-q rule contracts by 1 − µ1/L at every step

**AI-assisted proof (Claude)**


**Source.** J. Nutini, M. Schmidt, I. Laradji, M. Friedlander, H. Koepke, "Coordinate Descent Converges Faster with the Gauss-Southwell Rule Than Random Selection", ICML 2015 (PMLR 37), arXiv 1506.00552.

- ICML text, Sec. 8: they prove F(x^{k+1}) − F* ≤ min{1 − µ/(Ln), 1 − µ1/L + ε_k}·(F(x^k) − F*) for the GS-q rule, and "we conjecture that the above bound holds with ε_k = 0".
- arXiv v2, Sec. 8: "It is an open problem whether the GS-q rule obtains the rate (1 − µ1/L) in general."
- Nutini's thesis (UBC 2018, Sec. 2.7) still carries the ε_k term. Later work proves weaker forms only:
  - Karimireddy–Koloskova–Stich–Jaggi, AISTATS 2019: rate (1 − µ1/L)^{⌈t/2⌉}, for ℓ1 and box constraints only;
  - Song et al. 2017: a modified ℓ1 rule;
  - Ramesh et al. 2023: equality constraints, µ2-based.

## Setting

- Minimise F(x) = f(x) + Σ_{i=1}^n g_i(x_i) over x ∈ ℝⁿ.
- Each g_i is convex (proper; it may be an indicator function).
- f is convex, and µ1-strongly convex in the ℓ1 norm: f(y) ≥ f(x) + ⟨∇f(x), y − x⟩ + (µ1/2)‖y − x‖1².
- ∇f is coordinate-wise L-Lipschitz: |∇_i f(x + t e_i) − ∇_i f(x)| ≤ L|t|.
- F has a minimiser x*.
- The GS-q rule picks i_k minimising Q_i = min_t [∇_i f(x^k) t + (L/2)t² + g_i(x^k_i + t) − g_i(x^k_i)], and moves coordinate i_k by the minimising t.

## Theorem

F(x^{k+1}) − F* ≤ (1 − µ1/L)(F(x^k) − F*) at every step.

## Proof

Fix x = x^k and put h = F(x) − F*.

**Notation.**
- θ_i(t) = −[∇_i f(x) t + g_i(x_i + t) − g_i(x_i)]. Each θ_i is concave with θ_i(0) = 0, and may take the value −∞.
- q_i = sup_t [θ_i(t) − (L/2)t²] = −Q_i ≥ 0.
- ρ = µ1/L.

**Step 1 (descent).** By the coordinate-wise descent lemma, F(x^{k+1}) ≤ F(x) − max_i q_i.

**Step 2 (ρ ≤ 1/n).** Coordinate-wise smoothness gives (f(y + a e_i) + f(y − a e_i))/2 ≤ f(y) + La²/2. Averaging over one coordinate at a time, E_s f(x + a s) ≤ f(x) + nLa²/2 for uniformly random signs s ∈ {±1}ⁿ. Strong convexity in ℓ1 gives E_s f(x + a s) ≥ f(x) + µ1 n² a²/2, since the linear term averages to 0. Hence µ1 ≤ L/n.

**Step 3 (the gap).** Put d = x* − x and D = ‖d‖1 > 0 (if D = 0, then h = 0). Let B = f(x + d) − f(x) − ⟨∇f(x), d⟩. Then

  h = Σ_i θ_i(d_i) − B.

**Step 4 (per-coordinate bound).** Put M = max_i q_i/ρ. Let x_i ∈ [ρ, 1] and β_i = ρ/x_i ∈ (0, 1]. The point x_i + β_i d_i lies in the domain of g_i, by convexity. Concavity of θ_i with θ_i(0) = 0, followed by the definition of q_i, gives

  θ_i(d_i) ≤ θ_i(β_i d_i)/β_i ≤ (q_i + Lβ_i² d_i²/2)/β_i ≤ x_i M + (µ1/2) d_i²/x_i,

using Lρ = µ1.

**Step 5 (weights).** The function T ↦ Σ_i max(ρ, |d_i|/T) is continuous and nonincreasing. It tends to ∞ as T → 0 and to nρ ≤ 1 as T → ∞. So some T > 0 gives Σ_i x_i = 1 with x_i = max(ρ, |d_i|/T); if nρ = 1, any T ≥ max|d_i|/ρ works. Put z_i = T x_i = max(ρT, |d_i|), so Σ z_i = T and z_i ≥ |d_i|.

**Step 6 (lower bound on B, by randomising).** Let Y_i be independent, with Y_i = ±z_i and E Y_i = d_i.

- Upper bound. Replace Y_i by d_i one coordinate at a time. Each replacement uses the coordinate descent lemma at the point where coordinate i equals d_i; the linear term has mean 0. This gives E f(x + Y) ≤ f(x + d) + (L/2) Σ_i (z_i² − d_i²).
- Lower bound. Strong convexity in ℓ1, with ‖Y‖1 = T always, gives E f(x + Y) ≥ f(x) + ⟨∇f(x), d⟩ + (µ1/2) T².

Hence B ≥ (µ1/2) T² − (L/2) Σ_i (z_i² − d_i²). For each i, either x_i = ρ, so that L = µ1/x_i, or z_i = |d_i|, so that the term is 0. So L(z_i² − d_i²) = µ1(z_i² − d_i²)/x_i for every i. Since Σ_i z_i²/x_i = T² Σ_i x_i = T²,

  B ≥ (µ1/2) Σ_i d_i²/x_i.

**Step 7 (conclusion).** Summing Step 4 over i gives Σ_i θ_i(d_i) ≤ M + (µ1/2) Σ_i d_i²/x_i ≤ M + B. So h ≤ M, that is max_i q_i ≥ (µ1/L) h, and Step 1 finishes the proof. ∎

The proof works with any feasible comparison point in place of x*.

## Lean

COMPLETE in Lean for the theorem and the k-step rate: lean/GaussSouthwellQ.lean (Lean 4.36 + Mathlib). `#print axioms` shows only propext, Classical.choice and Quot.sound, and there is no sorry.

- `GSQ.gsq_step`: one GS-q step gives F(x⁺) − F(y) ≤ (1 − µ1/L)(F(x) − F(y)) for every feasible y.
- `GSQ.gsq_rate`: F(x_k) − F(y) ≤ (1 − µ1/L)^k (F(x_0) − F(y)).
- Setting: f on ℝⁿ has partial derivatives g x i, the partials are coordinate-wise L-Lipschitz, and f is µ1-strongly convex in ℓ1 with respect to g. Each G_i is convex on a convex set C_i, so indicators are covered. The GS-q minimising step is given as a hypothesis.
- Lemmas:
  - `descent`: the coordinate descent lemma, derived from the partials;
  - `Ex`, `Ex_upper`, `Ex_lower`, `gap_lower`: the randomised bound, as finite weighted averages over sign choices, by induction on a list of coordinates;
  - `mu_le`: µ1·n ≤ L, the case d = 0;
  - the choice of T by the intermediate value theorem.

## Remarks

- The bound is attained:
  - f = (L/2)‖x − c‖² with box constraints, starting near a corner;
  - diagonal quadratics with unequal curvatures and one coordinate blocked.
- Numerical checks:
  - random ℓ1-regularised quadratics, n ≤ 3, 60,000 steps: no step exceeded the bound;
  - Nelder–Mead adversarial search over box-constrained 2-D instances, 300 starts: largest excess 1e−15.
- Why the naive argument fails. Bounding B by (µ1/2)D² alone is false in general. For example, take f = diag(a,1) with coordinate 2 almost blocked: that bound gives h ≤ q/ρ + q, while in fact h = q/ρ. The randomised lower bound on B (Step 6) is what closes the gap. For a diagonal quadratic it reduces to x_i = µ1/a_i.
- Targeted test of the bad regime: 1,500 random non-diagonal quadratics, n ≤ 4, with far-away targets (steep, blocked coordinates) and box constraints, 30 points each, one coordinate far from x* and the others within 1e−6 to 1e−2. The largest value of hρ/q_max − 1 was −0.118, so the bound held every time.

## Claims search (1 Jan 2027)

- GitHub code, issue and README searches for "GS-q", "Gauss-Southwell" and the paper title: clean.
- isitsolved/journal, He's index.csv, omar7550/ml-optimization-frontiers (its coordinate-descent PEP folder treats smooth CD only): clean.
- OpenAlex: all 37 citers of W1871644925 whose full text mentions GS-q were screened by title. Read: Karimi–Nutini–Schmidt 1608.04636, Nutini–Laradji–Schmidt 1712.08859, Karimireddy et al. 1810.06999, Ramesh et al. 2307.01169, and Nutini's thesis (via WebFetch). None removes ε_k for general separable g_i.
