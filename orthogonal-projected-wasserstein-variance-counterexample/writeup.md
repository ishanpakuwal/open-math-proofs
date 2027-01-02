# Orthogonal directions can increase the variance of projected Wasserstein estimation

**AI-assisted proof (Claude)**

**Headline.** The conjecture of Rowland et al. fails for every number of support points M ≥ 4 in every dimension d ≥ 2 (and for M = 3 in the plane, by computer check). Lean: M = 4, d = 2, where the variance exactly doubles; the rest by hand.

## The question

M. Rowland, J. Hron, Y. Tang, K. Choromanski, T. Sarlos, A. Weller, "Orthogonal Estimation of Wasserstein Distances", AISTATS 2019 (PMLR 89; arXiv 1903.03784, v2). Section 4, verbatim:

> "(iii) orthogonal projection directions *always* lead to an improvement in estimator variance for the projected Wasserstein distance in the case M = 2; we conjecture that this holds more generally."

**Their setting.**
- Definitions (Section 3). η = (1/M) Σ δ\_{x\_m} and µ = (1/M) Σ δ\_{y\_m} are empirical distributions with M support points each and uniform weights 1/M. For v ∈ S^{d−1}, the *induced couplings* Σ\_v are the bijections σ with ⟨v, x\_i⟩ < ⟨v, x\_j⟩ iff ⟨v, y\_σ(i)⟩ < ⟨v, y\_σ(j)⟩. In degenerate cases one is chosen uniformly.
- The p-projected Wasserstein distance is PW\_p^p(η, µ) = E\_{v∼Unif(S^{d−1})}[f(v)], with f(v) = (1/M) Σ\_m ‖x\_m − y\_{σ\_v(m)}‖\_2^p.
- Estimators (Section 4.1). The i.i.d. estimator averages f(v\_1), …, f(v\_N) over i.i.d. uniform directions. The orthogonal estimator uses (v\_n) ∼ UnifOrt(S^{d−1}; N): the rows of a Haar-random orthogonal matrix, and for N a multiple of d, N/d independent such blocks.
- Their M = 2 result is the proposition in Section 4.2.2, stated for M = 2 and d = 2. It shows that the orthogonal estimator of PW is "stratified", hence has MSE at most that of the i.i.d. estimator. Both estimators are unbiased, so MSE = variance.

## Results

**Theorem 1 (Lean).** The conjecture is false for M = 4, d = 2, p = 2. Take
- X = {(1,0), (0,1), (−1,0), (0,−1)},
- Y = {(2,1), (−1,2), (−2,−1), (1,−2)}.

For every even N, the orthogonal estimator has exactly twice the variance of the i.i.d. estimator, and that variance is positive.

**Theorem 2 (by hand).** The conjecture fails for every M ≥ 4 and every dimension d ≥ 2, at every N that is a multiple of d. For M = 3 it fails in d = 2 (computer check). So, among M ≥ 2, the paper's M = 2 case is the only one where the conjecture can hold in the plane.

## Proof of Theorem 1

- Let R be the rotation by 90°. It maps X to X and Y to Y (cyclically).
- ⟨Rv, x⟩ = ⟨v, R⁻¹x⟩, so σ ∈ Σ\_{Rv} exactly when the conjugate of σ by that cyclic relabelling lies in Σ\_v. Distances are R-invariant, so f(Rv) = f(v) for every v, with the paper's uniform tie-breaking.
- Reversing v reverses both orders, so Σ\_{−v} = Σ\_v and f(−v) = f(v).
- In d = 2, a Haar orthogonal matrix has rows (cos θ, sin θ) and ±(−sin θ, cos θ), with θ uniform. So a block contributes f(v) + f(±Rv) = 2f(v). The orthogonal estimator with N = 2k is therefore the mean of k i.i.d. copies of f(v), with variance Var f / k. The i.i.d. estimator has variance Var f / (2k).
- f is not constant:
  - If v = (a, b) with a > 2b > 0, the projections are strictly ordered and Σ\_v = {(1 3)}, so f(v) = (2 + 10 + 2 + 10)/4 = 6. For example, v = (10, 1).
  - If b > 3a > 0, then Σ\_v = {id} and f(v) = 2. For example, v = (1, 10).
  - Each region is an open arc of directions, so Var f > 0.

Numerically, f = 2 on 40.96% of directions and f = 6 on 59.04%, so Var f = 3.869 (`scripts/check.py`).

**Lean.** `lean/OrthogonalProjectedWasserstein.lean` (344 lines, Lean 4 + Mathlib, standard axioms only) formalises this with the paper's definitions:
- `Induced` is the paper's Σ\_v, and `f` is the cost with uniform choice among induced couplings.
- `f_rot` and `f_neg` give the symmetries. `f_eq_six` and `f_eq_two` give the witness regions.
- `measurable_f` and `f_bound` show f is measurable with |f| ≤ 18.
- The angle law is uniform on [0, 2π). The orthogonal frame is (θ, ε) ↦ rows (cos θ, sin θ) and ε(−sin θ, cos θ), with a fair sign ε. This is the Haar law on O(2); that identification is standard and is not formalised.
- `OPW.main`: Var[orthogonal, N = 2] = 2 · Var[i.i.d., N = 2], and 0 < Var[i.i.d., N = 2] < Var[orthogonal, N = 2].
- The step from N = 2 to N = 2k (independent blocks) is not formalised. It divides both variances by k.

## Proof of Theorem 2

**Every M ≥ 4, d = 2.** Add j ≥ 0 copies of the origin to both X and Y. Both sets are symmetric about 0. For generic v, each has two negative projections, j zero ones and two positive ones, so the origins are matched to origins at cost 0 and the other points are matched as before. So f becomes (4/M)·(old f), and Theorem 1 applies unchanged. Coincident points are the paper's degenerate case (a); every induced coupling there has the same cost.

**Every d ≥ 3.** Put the same M ≥ 4 points in the coordinate plane E = span(e\_1, e\_2) of R^d.
- Then f(v) depends only on the angle θ of the projection Pv onto E, which is nonzero almost surely: f(v) = g(θ). By Theorem 1, g is bounded, not constant and has period π/2. Write g(θ) = a\_0 + Σ\_{j≥1} (a\_j cos 4jθ + b\_j sin 4jθ) in L².
- The rows of a Haar orthogonal matrix are exchangeable and each is uniform. So with N = d,
  Var\_orth = (1/d) [Var f + (d−1) Cov(f(v\_1), f(v\_2))], while Var\_iid = Var f / d.
  It is enough to show Cov(f(v\_1), f(v\_2)) > 0.
- Gram–Schmidt: v\_1 = G/|G| and v\_2 ∝ H − ⟨H, v\_1⟩v\_1, with G, H independent N(0, I\_d). Let θ\_1 be the angle of PG, r = |PG| and s = |G − PG|. Then θ\_1 is uniform and independent of (r, s).
- Given G, in the orthonormal basis (PG/r, its rotation by 90°) of E, the vector P(H − ⟨H, v\_1⟩v\_1) is, up to a positive factor, (c Z\_1, Z\_2). Here c = s/|G| ∈ (0, 1) almost surely (this needs d ≥ 3), and Z\_1, Z\_2 are independent N(0, 1).
  To see this, write PH = (u, w) in that basis and ⟨H − PH, G − PG⟩ = sξ. Then the first coordinate is (s/(r² + s²))(su − rξ), and su − rξ ∼ N(0, r² + s²).
- So θ\_2 = θ\_1 + Δ, where the law of Δ given G depends only on c, hence Δ is independent of θ\_1. Also tan Δ = T/c with T standard Cauchy, and e^{2iΔ} = (1 + iT/c)/(1 − iT/c). The map t ↦ ((1 + it)/(1 − it))^k is bounded and analytic in the upper half-plane. A Cauchy(0, γ) variable integrates such functions to their value at iγ, so
  E[e^{2ikΔ} | G] = ((c − 1)/(c + 1))^k.
  Hence E[cos 4jΔ | G] = ρ^{2j} and E[sin 4jΔ | G] = 0, with ρ = (1 − c)/(1 + c) ∈ (0, 1).
- Since θ\_1 is uniform and independent of Δ, Parseval gives
  Cov(g(θ\_1), g(θ\_1 + Δ)) = Σ\_{j≥1} ((a\_j² + b\_j²)/2) · E[ρ^{2j}] > 0,
  because some (a\_j, b\_j) ≠ 0.
- Therefore Var\_orth / Var\_iid = 1 + (d − 1)·Corr > 1 for N = d, and the same holds for N a multiple of d (independent blocks). In d = 2, c = 0 and ρ = 1, which recovers the factor 2.

Monte Carlo (`scripts/higher_dim_mc.py`, 10^5 frames) gives Var\_orth/Var\_iid = 2.00, 1.195 and 1.026 for d = 2, 3, 5 with M = 4, and the same ratios with two origins added (M = 6).

**M = 3, d = 2 (computer check, not in Lean).** Take
- X = {(−2,−1), (−5,3), (3,−1)},
- Y = {(0,−1), (6,4), (0,7)}.

f is constant between finitely many tie directions, so Var f and Cov(f(v), f(Rv)) are finite sums over arcs (`scripts/m3_check.py`). This gives Var f = 104.37 and Cov = 97.48. So Var\_orth / Var\_iid = 1 + Cov/Var f = 1.934 for N = 2. (A d = 2 frame is {v, ±Rv}, and f(−w) = f(w), so the formula applies.) Monte Carlo agrees, and also gives ratios 1.38 (d = 3) and 1.15 (d = 5) for this configuration embedded in a plane. Those are numerics only: Theorem 2's argument needs period π/2, which a 3-point configuration cannot have.

**Still open.** M = 2 in d ≥ 3. The paper's proposition is for d = 2; numerically the covariance stays negative in d = 3, 4, 10.

## Earlier claims

- GitHub code, issue and README searches: arXiv id, "projected Wasserstein", "orthogonal" with the authors' surnames.
- The OpenAlex citers (77) by title, with 2509.10166 (Repulsive Monte Carlo for sliced Wasserstein, 2026) and 2005.13590 read on this point. They analyse only the sliced Wasserstein variance.
- Nothing found.
- The paper itself already shows that orthogonal coupling can be worse for *sliced* Wasserstein. This is the projected version, where the conjecture said it could not happen.
