# Radially symmetric negative curvature does not force harmonicity

**AI-assisted proof (Claude)**

**Source.** J. Shomberg, "A note on surfaces with radially symmetric nonpositive Gaussian curvature", Mathematica Bohemica 130 (2005), no. 2, 167–176 ([dml.cz](https://dml.cz/handle/10338.dmlcz/134135)).

**Question (Conjecture 4.1, verbatim up to notation).** "Suppose u is C² function on some region Ω in ℝ² with K\_u = −[d/ds arctan(r n s^{n−1})]² < 0, where n ∈ ℕ, r ∈ (0,∞) and s = |z|. Then is u harmonic?" Here K\_u = (u\_xx u\_yy − u\_xy²)/(1 + u\_x² + u\_y²)² is the Gaussian curvature of the graph (the paper's definition). The paper's Theorem 3.7 gives harmonic solutions (real and imaginary parts of f₁ = σcz^n + C₂ and of a Lerch-Phi family f₂); it says uniqueness "is not yet determined".

## Answer: no, for every n ≥ 2 and every r > 0

(For n = 1 the prescribed curvature is 0, which the question excludes by "< 0".)

Put m(s) = r n s^{n−1} and fix A ∈ (0, 1). Let s₀ > 0 be such that q(s) := A − (n−1)/(1 + m(s)²) lies in (0, 1) for all s > s₀ (possible since q increases to A as s → ∞). On the annulus Ω = {s₀ < |z| < ∞} (a region) let

  u(x, y) = F(|z|),  F(s) = ∫\_{s₁}^{s} √(1/q(t) − 1) dt  (any fixed s₁ > s₀).

F is smooth on (s₀, ∞) and u is smooth on Ω.

**Curvature.** For a radial function F(s), the Hessian has eigenvalues F'' (radial) and F'/s (tangential) and |∇u|² = F'², so K\_u = F'F''/(s(1 + F'²)²) = −(1/(2s)) d/ds[1/(1 + F'²)]. Here 1/(1 + F'²) = q(s), and

  −(1/(2s)) q'(s) = −(1/(2s)) · (n−1) · 2mm'/(1 + m²)² = −m'²/(1 + m²)²,

using s m' = (n−1) m. This is exactly −[d/ds arctan m(s)]² < 0 for s > 0.

**Not harmonic.** A radial harmonic function is a log s + b, so F' = a/s → 0 as s → ∞. Our F'(s) = √(1/q − 1) → √(1/A − 1) > 0. So u is not harmonic on Ω (and not harmonic on any open subset, since Δu = F'' + F'/s is real-analytic in s and not identically zero).

**Concrete case n = 2, r = 1, A = 1/2.** F'(s) = √((4s² + 3)/(4s² − 1)) on |z| > 1/2; K\_u = −4/(1 + 4|z|²)² = −[d/ds arctan(2s)]², and Δu = (4s² − 3)(4s² + 1)/(s(4s² − 1)^{3/2}(4s² + 3)^{1/2}), zero only on the circle |z| = √3/2.

**Remark.** A = 1 with n = 2 gives F' = 1/(2r s), i.e. u = Re((1/(2r)) log z), a harmonic solution on the slit plane that is not among the families f₁, f₂ of Theorem 3.7.

## Which region

The question says "some region Ω in ℝ²", and the paper's own Theorem 3.7 works on the slit plane {ρe^{iθ} : ρ > 0, |θ| < π}, which does not contain the origin. So any domain is allowed. The annulus above is a region. Restricting u to any disc (or square) in it gives a convex, hence simply connected, example; the Lean statement uses the open square (1/2, 3/2) × (−1/2, 1/2).

What this does not settle: the version where Ω must contain the origin. A radial u cannot work there, because F'(0) = √(1/q(0) − 1) ≠ 0 gives a cone point at 0. For n = 2 the curvature at 0 is −4r² < 0, so the equation is hyperbolic near 0, and Cauchy–Kovalevskaya with non-harmonic analytic Cauchy data should give non-harmonic solutions on a small disc around 0. That is only a sketch and was not checked in detail. For n ≥ 3 the curvature vanishes at 0, and we say nothing about that case.

## Lean

Lean 4 (toolchain 4.36) with Mathlib. The proof uses standard axioms only (propext, Classical.choice, Quot.sound), with no sorry and no native\_decide. The file is `lean/Main.lean` (317 lines). The case formalised is n = 2, r = 1.

- Definitions. Partial derivatives are real one-variable `deriv`s of slices. `curv u = (u_xx u_yy − u_xy²)/(1 + u_x² + u_y²)²` (the paper's K\_u) and `lap u = u_xx + u_yy`.
- `SH.curv_U`: for any F with F'(s) = √((4s²+3)/(4s²−1)) for s > 1/2, the curvature formula K\_u = −[d/ds arctan(2s)]² holds at every point of the annulus |z| > 1/2, where u(x, y) = F(√(x²+y²)).
- `SH.lap_U_ne`: u\_xx + u\_yy ≠ 0 at (1, 0).
- `SH.exists_F`: such an F exists, namely F(s) = ∫₁^s F'.
- `SH.conjecture_4_1_fails`: there are an open connected Ω (the square above) and a u that is C² on Ω, whose curvature is −[d/ds arctan(1·2·s^{2−1})]² < 0 at every point of Ω, and which is not harmonic at a point of Ω.

The general n ≥ 2, r > 0 statement above is by hand plus sympy (`check.py`), not in Lean.

## Checks

`check.py`: exact sympy identities (the n = 2 example and the general n, r, A formula give K\_u − target = 0; the Laplacian formula), and a finite-difference check of K\_u and Δu for the two-dimensional function at three points.

## Earlier claims

None found: our own results; GitHub README, issue and code searches ("Shomberg", "radially symmetric" "Gaussian curvature"); MathNotSlop, 12fn, wray-lee, hundred-papers, Toolblox, ZachL111, KAVentures READMEs; He's index; isitsolved/journal code search; OpenAlex: one citing work (Eftekharinasab, arXiv 1012.3846), which treats harmonic polynomials only and does not address the question.
