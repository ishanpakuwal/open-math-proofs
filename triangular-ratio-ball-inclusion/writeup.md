# Sharp inclusions between triangular ratio metric balls and hyperbolic balls (Rainio's Conjecture 5.5)

**AI-assisted proof (Claude)**

## Source

Oona Rainio, *Inclusion properties of the triangular ratio metric balls*, Bull. Iranian Math. Soc. 49 (2023), arXiv 2207.01495, Conjecture 5.5 (p. 21), from computer tests. (Catalog: 10m-u/open-problems-catalog Q2841, open as of 7 Oct 2026.)

**Notation.** In the unit ball B^n (n ≥ 2):

- s(x,y) = |x−y| / inf_{|ζ|=1}(|x−ζ| + |y−ζ|) is the triangular ratio metric.
- ρ(x,y) = 2 arsh(|x−y| / √((1−|x|²)(1−|y|²))) is the hyperbolic metric.
- B_d(x,r) = {y : d(x,y) < r} is the ball of radius r in the metric d.

Write a = |x|.

**Conjecture 5.5.** For x ∈ B^n and 0 < t < 1:

    B_ρ(x,R_0) ⊆ B_s(x,t) ⊆ B_ρ(x,R_1)   iff   R_0 ≤ log(1 + 4t/((1−t)(1+a)))  and  R_1 ≥ 2 arsh(2t/√L(t,a)),

where L(t,a) = max{ l_1, l_2 }, with l_1 = (1+t)(1+a)(1−3t+a(1+t)) and l_2 = (1−t)(1−a)(1+3t−a(1−t)). The conjecture also contains an equivalent formulation with s-balls inside and outside a ρ-ball (radii t_0, t_1).

## Result

**Theorem.** Conjecture 5.5 is true, in every dimension n ≥ 2.

As Rainio notes before stating it, the "only if" directions are her Lemma 5.3, and the case t ≥ |x| of the right-hand inclusion is her Corollary 5.4. What remains is:

- (A) B_ρ(x,R_0) ⊆ B_s(x,t) for R_0 = log(1 + 4t/((1−t)(1+a))), for all 0 < t < 1;
- (B) B_s(x,t) ⊆ B_ρ(x,R_1) for R_1 = 2 arsh(2t/√L(t,a)), for 0 < t < a.

The t_0, t_1 formulation follows the same way. Statement (A) is the t_1 statement read backwards. Statement (B), in the form of inequality (5) below, gives the t_0 statement whenever th(R/2) ≤ 2a/(1+a²); otherwise the t_0 bound is the second term of Rainio's Corollary 5.4.

In detail, put τ = th(R/2). Rainio's conjectured t_0 bound is τ(1−a²)/(2(1−aτ) − |2a − τ(1+a²)|).

- If τ ≤ 2a/(1+a²), the denominator is 2 − 2a + τ − 2aτ + a²τ = (1−a)(2 + τ − aτ). The bound is then τ(1+a)/(2+τ−aτ) = ψ(τ), and (5) gives B_s(x,t_0) ⊆ B_ρ(x,R) for t_0 ≤ ψ(τ).
- If τ > 2a/(1+a²), the denominator is (1+a)(2 − τ − aτ), and the bound is τ(1−a)/(2−τ−aτ). Using e^R − 1 = 2τ/(1−τ), this equals the second term (1−a)(e^R−1)/(3+e^R−a(e^R−1)) of Corollary 5.4.

We also use the identity l_1 − l_2 = 4(a − t)(1 + at), so L = l_1 exactly when t ≤ a.

## Proof of (A)

Fix x, y with a = |x|, b = |y|, d = |x−y| > 0. Put P = (1−a)(1−b) and Q = (1−a²)(1−b²).

**(L1) For every unit vector ζ: (|x−ζ| + |y−ζ|)² ≥ d² + 4P.**

Let u = |x−ζ| and v = |y−ζ|. Let α be the angle between x−ζ and −ζ, β the angle between y−ζ and −ζ, and θ the angle between x−ζ and y−ζ. Then:

- By the law of cosines, (u+v)² − d² = 2uv(1 + cos θ) = 4uv cos²(θ/2).
- The triangle inequality for angles gives θ ≤ α + β < π, so cos²(θ/2) ≥ cos²((α+β)/2) ≥ cos α cos β. The last step is (1 + cos(α+β))/2 ≥ (cos(α+β) + cos(α−β))/2.
- From a² = |ζ + (x−ζ)|² = 1 + u² − 2u cos α we get u cos α = (1 − a² + u²)/2 ≥ 1 − a, because u ≥ 1 − a. Likewise v cos β ≥ 1 − b.

Hence (u+v)² − d² ≥ 4(u cos α)(v cos β) ≥ 4P. ∎

Taking the infimum over ζ:

    s(x,y) ≤ d / √(d² + 4P).                                   (1)

**(L2) d/√(d² + 4P) ≤ F(ρ(x,y)), where F(ρ) := k(e^ρ − 1)/(4 + k(e^ρ − 1)) and k = 1 + a.**

From ch ρ = 1 + 2d²/Q we get e^ρ − 1 = (2d/Q)(d + √(d² + Q)). Write E = e^ρ − 1. Cross-multiplying and rationalising √(d² + 4P) − d, the inequality becomes d(d + √(d² + 4P)) ≤ kEP. Since kP/Q = 1/(1+b), this is

    (1+b) √(d² + 4P) ≤ (1−b) d + 2 √(d² + Q).

Both sides are positive. Squaring, cancelling, and dividing by 4(1−b), it becomes

    d² + d √(d² + Q) + (1−a)(1+b)(a−b) ≥ 0.                    (2)

If a ≥ b, (2) is clear. If b > a, the left side increases in d, and d ≥ b − a. At d = b − a, (2) reduces to √((b−a)² + Q) ≥ 1 − ab, which holds with equality because (b−a)² + Q = (1 − ab)². ∎

**Conclusion.** F is strictly increasing, and F(R_0) = t because k(e^{R_0} − 1) = 4t/(1−t). So by (1) and (L2), ρ(x,y) < R_0 implies s(x,y) ≤ F(ρ(x,y)) < F(R_0) = t. This is (A). Equality throughout occurs for y on the segment from x to x/|x|, which is the point y_0 of Rainio's Lemma 5.3.

## Proof of (B)

Let x = a e_1 (by rotation) and let T be the Möbius self-map of B^n with T(x) = 0. It maps the unit sphere onto itself. Its inverse satisfies the standard distance formula

    |T^{-1}(P) − T^{-1}(Q)| = (1 − a²)|P − Q| / (|e_1 + aP| |e_1 + aQ|)

(mobius_check.py checks this numerically), and |T(y)| = th(ρ(x,y)/2). Put Y = T(y), τ = |Y|, and W = T(ζ) for |ζ| = 1. Then

    s(x,y) = τ · sup_{|W|=1} |e_1 + aW| / (|e_1 + aY| + |Y − W|).        (3)

**Claim.** For every Y with |Y| = τ there is a unit vector W with

    |e_1 + aW| (2 + τ − aτ) ≥ (1 + a)(|e_1 + aY| + |Y − W|).            (4)

*Proof.* If a = 0, any W works, because |Y − W| ≤ 1 + τ. If a > 0, put p = −e_1/a, which lies outside the closed ball. Then |e_1 + aZ| = a|Z − p| for every Z. Let W be the point where the ray from p through Y leaves the ball. Then Y lies between p and W, so |W − p| = |Y − p| + |Y − W|. Substituting, (4) becomes

    (1−a)(1+τ)|Y − p| ≥ ((1−a)(1−aτ)/a)|Y − W|,   i.e.   (1+τ)|e_1 + aY| ≥ (1 − aτ)|Y − W|.

This holds because |e_1 + aY| ≥ 1 − aτ and |Y − W| ≤ |Y| + |W| = 1 + τ. ∎

By (3) and (4), every y satisfies

    s(x,y) ≥ ψ(τ) := τ(1+a)/(2 + τ − aτ),   with τ = th(ρ(x,y)/2).      (5)

ψ is strictly increasing, since ψ'(τ) has numerator 2(1+a) > 0.

Now let 0 < t < a and let τ_1 solve ψ(τ_1) = t, that is τ_1 = 2t/D with D = (1+a) − t(1−a). Then

    sh(R/2) = τ_1/√(1 − τ_1²) = 2t/√(D² − 4t²),

and D² − 4t² = (D − 2t)(D + 2t) = (1 − 3t + a(1+t))(1+a)(1+t) = l_1 = L(t,a). (Here τ_1 < 1, i.e. D > 2t, because D − 2t − (1−a)² = (a − t)(3 − a) > 0 for t < a.) So th(R_1/2) = τ_1. If s(x,y) < t, then by (5) ψ(τ_y) < t = ψ(τ_1), so τ_y < τ_1 and ρ(x,y) < R_1. This is (B). Equality occurs for y on the segment from x towards the origin, which is the point y_1 of Rainio's Lemma 5.3. ∎

## Checks (numerical, not part of the proof)

- radii_check.py traces the s-circle in the plane through 0, x and y, and compares the true extreme hyperbolic radii with the conjectured formulas. They agree to 6 digits for a ∈ {0, 0.2, 0.5, 0.8} and t ∈ {0.1, 0.3, 0.6, 0.9}.
- ineq_check.py tests (L1) and (L2) at 200,000 random points in dimensions 2 to 4. The smallest slacks are 5.9·10⁻⁵ and 5·10⁻¹⁴, both nonnegative.
- mobius_check.py checks the Möbius distance formula and identity (3) in R³.

Lean: see "Lean check" at the end.

## Earlier answers

**Claimed earlier.** C. Panorias, "Boundary-Distance Profiles and Sharp Extrema for Barrlund Metrics: A Proof of Rainio's Conjecture 5.5" ([Zenodo 23882705](https://doi.org/10.5281/zenodo.23882705), first posted 2 November 2026), and a second paper ([Zenodo 24270877](https://zenodo.org/records/24270877), 16 November 2026) state proofs of the complete conjecture in every dimension. We read the abstracts as they stand now, not the proofs. The proof here was found separately and is checked in Lean.

## Lean check

File: [TriangularRatio.lean](TriangularRatio.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean TriangularRatio.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** the whole conjecture (`conjecture_5_5`), both the inclusions and their sharpness, in every nonzero real inner product space, so in every dimension.
- **Assumed:** Nothing beyond Mathlib. Rainio's Lemma 5.3 and Corollary 5.4 are not needed as assumptions.
- **By hand only:** nothing in the theorem.
