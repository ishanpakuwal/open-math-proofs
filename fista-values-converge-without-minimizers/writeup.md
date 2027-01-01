# FISTA's function values always converge to inf h, under only the parameter condition (39)

**AI-assisted proof (Claude)**

**Source.** H. H. Bauschke, M. N. Bùi, X. Wang, "Applying FISTA to optimization problems (with or) without minimizers", Math. Program. 184 (2020); arXiv 1811.09313 (v2 read).

**Setting** (their Assumption 1.1 and (39)):
- f is convex and Fréchet differentiable, with ∇f β-Lipschitz; g ∈ Γ₀(H); γ ∈ ]0, 1/β]; h = f + g; T = Prox_{γg}(Id − γ∇f).
- τ₁ ≥ 1 and τ_{n+1} ∈ [τ_n, (1 + √(1 + 4τ_n²))/2].
- FISTA: x_n = T y_n and y_{n+1} = x_n + α_n(x_n − x_{n−1}), with α_n = (τ_n − 1)/τ_{n+1}.
- Argmin h may be empty, and inf h may be −∞.

Their Theorem 5.3 proves inf_{n≥m} h(x_n) = inf h, that is, liminf h(x_n) = inf h. Remark 5.4 says: "we do not know whether or not (h(x_n)) converges to inf h". The concluding list asks:

> **P1.** "In Theorem 5.3, is it true that h(x_n) → inf h?"

Their Theorem 5.5 answers it when inf h > −∞ and sup n/τ_n < ∞.

## Answer: yes, always

**Theorem.** Under Assumption 1.1 and (39), h(x_n) → inf h ∈ [−∞, +∞[. No minimizer is needed, inf h may be −∞, and no growth condition on τ_n is needed.

## Proof

Write Δ_n = x_n − x_{n−1} and σ_n = h(x_n) + ‖Δ_n‖²/(2γ).

By their Lemma 5.2 (from Attouch–Cabot), σ_n decreases to some L* ∈ [−∞, +∞[. Since h(x_n) ≤ σ_n, it suffices to show L* ≤ inf h. If L* = −∞ we are done. Suppose instead that inf h < L* < +∞, and pick z with h(z) < L*. Put κ := L* − h(z) > 0.

**(a) Known facts.**
- σ_n ≥ L* is bounded below, so Lemma 5.2(iii)(a) gives Σ(1 − α_n²)‖Δ_n‖² < ∞.
- Also 1 − α_n² ≥ 1 − α_n ≥ 1 − (τ_n − 1)/τ_n = 1/τ_n. Hence
  **Σ_n ‖Δ_n‖²/τ_n < ∞.**  (1)
- From (39): τ_{n+1} − τ_n ≤ 1/2 + 1/(8τ_n) ≤ 5/8, so τ_n ≤ τ₁ + 5n/8 and Σ 1/τ_n = ∞.

**(b) One-step Lyapunov inequality** (the standard FISTA estimate; their Lemma 3.2). Set w_n = x_{n−1} + τ_n Δ_n, a_n = h(x_n) − h(z) and R_n = ‖w_n − z‖²/(2γ). Then
  τ_{n+1}² a_{n+1} + R_{n+1} ≤ (τ_{n+1}² − τ_{n+1}) a_n + R_n.
To derive it, apply h(Ty) + ‖Ty − u‖²/(2γ) ≤ h(u) + ‖y − u‖²/(2γ) (valid for γ ≤ 1/β) with u = (1 − 1/τ_{n+1}) x_n + z/τ_{n+1}, then use convexity of h.

**(c) Summation.** Sum (b) over n = N, …, M−1. With c_n := τ_n² − τ_{n+1}² + τ_{n+1}, which satisfies 0 ≤ c_n ≤ τ_{n+1} by (39):
  Σ_{n=N+1}^{M−1} c_n a_n ≤ K_N − τ_M² a_M,  where K_N = R_N + (τ_{N+1}² − τ_{N+1}) a_N.

**(d) Lower bound on a_n.** Because σ_n ≥ L*, we have a_n = σ_n − ‖Δ_n‖²/(2γ) − h(z) ≥ κ − ‖Δ_n‖²/(2γ) for every n. Use this on both sides of (c). Note Σ_{n=N+1}^{M−1} c_n = τ_{N+1}² − τ_M² + P_M with P_M := Σ_{k=N+2}^{M} τ_k. The terms κτ_M² cancel, and
  κ P_M ≤ K'_N + (1/(2γ)) [ Σ_{n=N+1}^{M−1} c_n ‖Δ_n‖² + τ_M² ‖Δ_M‖² ].
Since c_n ≤ τ_{n+1} ≤ τ_M²/τ_{n+1} for n < M, the bracketed sum is at most τ_M² η_N, where η_N := Σ_{n>N} ‖Δ_n‖²/τ_n → 0 by (1). So
  ‖Δ_M‖² ≥ (2γκ P_M − 2γK'_N)/τ_M² − η_N  for all M > N+1.  (2)

**(e) Lower bound on P_M.** Increments of τ are at most 1, so τ_k ≥ τ_M − (M − k). For large M the last ⌊τ_M⌋ indices lie in [N+2, M], because τ_M ≤ τ₁ + 5M/8. Hence P_M ≥ τ_M²/2. Also P_M ≥ M − N − 1 → ∞.

**(f) Conclusion.** Fix N with η_N ≤ γκ/4. For large M, (2) gives
  ‖Δ_M‖² ≥ γκ P_M/τ_M² + (γκ P_M − 2γK'_N)/τ_M² − γκ/4 ≥ γκ/2 + 0 − γκ/4 = γκ/4.
Then Σ ‖Δ_M‖²/τ_M ≥ (γκ/4) Σ 1/τ_M = ∞, which contradicts (1). So L* ≤ inf h, and inf h ≤ h(x_n) ≤ σ_n → L* gives h(x_n) → inf h. ∎

**Remarks.**
- The proof does not use Theorem 5.3 (liminf) or Theorem 5.5. It reproves both value statements, and drops inf h > −∞ and sup n/τ_n < ∞.
- The idea: persistent "kinetic energy" ‖Δ_n‖² is forbidden by (1), and without it the Lyapunov sum forces the values down.
- Only the value question P1 is settled. P2 and P3 are untouched. P3, weak convergence of the iterates, is the 2025 milestone, and arXiv 2612.10287 shows FISTA converges only weakly.

## Checks

`scripts/check.py` runs FISTA on a logistic-plus-quadratic f with a half-space g and random bursty τ_n satisfying (39). The inequality in (b) held at all 20,000 steps, with 0 violations.

## Status

- COMPLETE in Lean: `lean/FistaValues.lean` (Lean 4.36, Mathlib), no sorry, standard axioms only (propext, Classical.choice, Quot.sound).
- What it proves, with nothing from the source taken as a hypothesis: E a real Hilbert space; f : E → ℝ convex with gradient ∇f that is β-Lipschitz; g convex on a convex set D (its domain); γ > 0 with γβ ≤ 1; for n ≥ 1, x_n ∈ D minimises g(u) + ‖u − (y_n − γ∇f(y_n))‖²/(2γ) over D (existence of the prox is not needed); y_{n+1} = x_n + ((τ_n − 1)/τ_{n+1})(x_n − x_{n−1}); τ nondecreasing, τ_1 ≥ 1 and τ_{n+1} ≤ (1 + √(1 + 4τ_n²))/2. Then:
  - `FISTA.fista_values`: for every z ∈ D and ε > 0, eventually f(x_n) + g(x_n) < f(z) + g(z) + ε;
  - `FISTA.fista_tendsto_inf`: if h = f + g is bounded below on D ≠ ∅, h(x_n) → inf_D h;
  - `FISTA.fista_tendsto_atBot`: if h is unbounded below on D, h(x_n) → −∞.
- The file proves the one-step inequality (b) itself (descent lemma by the mean value theorem, gradient inequality, prox optimality by a convex-combination perturbation), the sufficient decrease of σ_n (Lemma 5.2's role), and steps (c)–(f) (`seq_contra`).
- Lower semicontinuity of g is not used: the minimiser is given.

## Claims search (1 Jan 2027)

- Searched: GitHub code search for the id and for "FISTA" "without minimizers", and isitsolved; issues; README search for the id; the READMEs of ml-optimization-frontiers (which has only Kim–Fessler and restart items), open-math-progress, MathNotSlop and open-math-proofs; He's index; all 15 OpenAlex citers by title; Bauschke's later FISTA papers 2601.15398 and 2612.10287 (neither mentions P1); a web search of the wording. Nothing was found.
- The authors' own later version (dated 2 July 2019, on M. N. Bùi's web page) still lists P1 as open. GitHub issue, code and README searches, and the Strong-convergence (arXiv 2407.17063) and iterates (arXiv 2511.12665) FISTA papers, do not treat the values without minimizers.
- Not read: Attouch–Cabot, *Convergence rates of inertial forward-backward algorithms*, SIAM J. Optim. 28 (2018) (no open full text could be reached: HAL and the publisher are blocked here, and the other copy found has only the abstract). It is the source of Lemma 5.2, and Bauschke–Bùi–Wang cite it and still pose P1. Also unread: Attouch–Cabot, *Convergence rate of inertial proximal algorithms with general extrapolation and proximal coefficients* (HAL only).
