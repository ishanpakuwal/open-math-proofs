# Nesterov's method is unstable on switching quadratics once κ > 17.06

*A short answer to a conjecture of Gibson et al. (TMLR 2025). The phenomenon may be known to people who work on switched systems.*

**AI-assisted proof (Claude)**

**Source.** T. E. Gibson, S. Acharya, A. Parashar, J. E. Gaudio, A. M. Annaswamy, "On the stability of gradient descent with second order dynamics for time-varying cost functions", TMLR 02/2025 (arXiv 2405.13765v3), Sec. 4.2: "while Nesterov's method does indeed have some stability guarantees for fixed quadratic cost functions (Chen et al., 2018; Lessard et al., 2016), we conjecture that those guarantees vanish when the quadratic cost functions vary over time."

**Reading of the conjecture.** The guarantees they cite (Lessard et al. 2016; Chen et al. 2018) are for the constant-parameter method α = 1/L, β = (√κ−1)/(√κ+1) on a fixed quadratic with Hessian in [μ, L], where the iterates converge linearly. We keep exactly these parameters, fixed in advance from μ and L (they do not follow h_t), and we keep the minimiser fixed at 0. So the example does not use a moving minimiser, which would be a weaker form of time variation.

**Claim (the conjecture holds, with an explicit threshold).** Take constant-parameter Nesterov for μ-strongly convex, L-smooth functions, with κ = L/μ, α = 1/L and β = (√κ−1)/(√κ+1):
x_{t+1} = y_t − α∇f_t(y_t), y_{t+1} = x_{t+1} + β(x_{t+1} − x_t).

Apply it to the 1-D quadratics f_t(x) = (h_t/2)x² with h_t ∈ {μ, L}. Every f_t is μ-strongly convex and L-smooth, and all of them have the common minimiser 0. Use the periodic schedule of m steps with h = μ followed by one step with h = L. If max_m m(1−1/√κ)^{m+1} > 1, which happens exactly when κ > κ* ≈ 17.055, the iterates grow geometrically from generic starting points. For large κ the growth factor per period is about √κ/e.

**Proof.** In the state (x_{t+1}, x_t), one step is the matrix A(h) = [[(1+β)q, −βq], [1, 0]], where q = 1 − αh.
- For h = μ: q = 1 − 1/κ and βq = r², where r = 1 − 1/√κ. Also (1+β)q = 2r. So A(μ) = [[2r, −r²], [1, 0]] is a Jordan block with the double eigenvalue r. By induction, A(μ)^m = [[(m+1)r^m, −m r^{m+1}], [m r^{m−1}, −(m−1) r^m]].
- For h = L: q = 0, so A(L) = [[0, 0], [1, 0]].
- The period matrix A(L)A(μ)^m = [[0, 0], [*, −m r^{m+1}]] has eigenvalues 0 and −m r^{m+1}. Its spectral radius is therefore m r^{m+1}. When this exceeds 1, the iterates grow like (m r^{m+1})^{t/(m+1)} along a dense set of starting points.
- m r^{m+1} is maximised near m ≈ √κ, where it is about √κ/e. So the factor exceeds 1 for every κ ≥ 18 (κ = 18, m = 3: 3(1 − 1/√18)^4 ≈ 1.024). For κ = 17 it stays below 1 for all m (maximum ≈ 0.9975, at m = 4).

**Exact instance.** κ = 100, so r = 9/10 and β = 9/11. For m = 9 the period-10 matrix has eigenvalue −9·(9/10)^{10} = −31381059609/10000000000 ≈ −3.138, checked in rational arithmetic. Each block of 10 steps multiplies the state by about 3.14.

**Lean.** [lean/NesterovSwitch.lean](lean/NesterovSwitch.lean) (94 lines, Lean 4 with Mathlib, axioms propext, Classical.choice, Quot.sound) defines the actual Nesterov iteration on f_t(x) = (h_t/2)x² (gradient h_t·y) with μ = 1, L = κ, α = 1/κ, β = (√κ−1)/(√κ+1), the schedule h = 1, 1, 1, κ repeated, and the start x_0 = 0, x_{−1} = 1. It proves `unbounded`: for every real κ ≥ 18 and every M there is a t with |x_t| > M. The steps are: one period maps (0, v) to (0, −3r⁴v); then 3r⁴ > 1 using √κ ≥ 4.24. The κ ∈ (17.055, 18) range and general μ (by rescaling) are by hand.

**Scope.** Only this one schedule family (μ/L switching) is analysed. For κ ≤ 17, a search over all {μ,L} schedules of period ≤ 10 found no instability (κ = 10: best rate 0.90), but no proof covers that range. Adding a constant to each f_t changes nothing, and any d ≥ 1 works (embed the example in one coordinate).

**Prior work.** The closest earlier result: L. Madden, S. Becker and E. Dall'Anese, "Bounds for the tracking error of first-order online optimization methods" (arXiv 2003.02400; J. Optim. Theory Appl. 2021), Sec. 3, "rotating quadratic". There the Hessian alternates between diag(μ, L) and diag(L, μ) with a fixed minimiser, which in one coordinate is the schedule μ, L, μ, L, ... . They show that the heavy-ball (Polyak) method with its usual parameters diverges on it for every κ ≥ 6, while Nesterov's method with step 1/L stays stable on that period-2 schedule. So instability of a momentum method under switching quadratics with a common minimiser was already known for heavy ball. The note's contribution is the Nesterov case, which needs the longer schedule (m steps at μ, then one at L), with the threshold κ* ≈ 17.055. Instability of momentum methods under switching is a known phenomenon in control; continuous-time Nesterov flows with restarts are studied for switched systems in Poveda et al. (arXiv 2008.03903). We found no earlier statement of this Nesterov example, but it may be folklore.

Searched: works on momentum methods under time-varying or switched quadratic costs (web, arXiv full texts of the closest papers, among them 2003.02400, 2601.12238, 2009.13770, 2008.03903 and 2501.13244); GitHub issue, code and README searches (the formalisation of the source paper in google-deepmind/formal-papers-2024 does not touch this conjecture); indexes of AI-written preprints and results. OpenAlex lists no works citing the source paper.
