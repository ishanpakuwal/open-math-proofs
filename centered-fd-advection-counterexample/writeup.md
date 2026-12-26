# Remark 16 of Hadjimichael–Ketcheson–Lóczi fails for some centered finite-difference schemes

**AI-assisted proof (Claude)**

**Source.** Y. Hadjimichael, D. I. Ketcheson, L. Lóczi, *Positivity preservation of implicit discretizations of the advection equation*, arXiv:2105.07403 (May 2021; WIAS preprint 2846), Section 4.1, Remark 16:

> "we conjecture the following: given an arbitrary finite difference centered discretization in space coupled with the θ-method, then M_{1,m} < 0 for even m, and for all values ν > 0 and θ ∈ (0, 1] — that is, ν₀ = 0 can be chosen in general."

Here M is the circulant full-discretization matrix of the periodic advection equation, whose first row is given by the paper's formula (54),

  M_{1,j} = (1/m) Σ_{l=1}^{m} [ (1 − θ(1−θ)ν²ψ(ξ_l)²) cos((j−1)ξ_l) + νψ(ξ_l) sin((j−1)ξ_l) ] / (1 + θ²ν²ψ(ξ_l)²),  ξ_l = 2π(l−1)/m,

and ψ is the symbol of the centered scheme D u_j = Σ_r c_r (u_{j+r} − u_{j−r})/(2h), namely ψ(x) = Σ_r c_r sin(rx). Consistency means Σ_r r c_r = 1.

(The companion conjecture for Fourier spectral collocation, in Section 4.2 of the same paper, is true; see [spectral-theta-method-positivity](../spectral-theta-method-positivity/writeup.md).)

## Result

Remark 16 is false as stated. Two consistent, second-order, 5-point centered schemes give M_{1,m} > 0:

1. **Averaged scheme** D u_j = (u_{j+1} − u_{j−1} + u_{j+2} − u_{j−2})/(6h), so ψ(x) = (sin x + sin 2x)/3. For m = 8 and a = θν,

   M_{1,8} = −(1/(4θ)) F(a),  F(a) = −3a (a⁴ − 24a³ − 126a² − 216a − 648) / ((a² + 9)(a⁴ + 108a² + 324)).

   The quartic has exactly one positive root a\* ≈ 28.683 (between 28 and 29). So **M_{1,8} > 0 for every θ ∈ (0, 1] and every ν > a\*/θ**, which is the opposite of the large-ν behaviour that the paper proves for the standard 4th- and 6th-order schemes (Proposition 1). For example θ = 1, ν = 57 gives F(57) = −1334465/48745834 and M_{1,8} = 1334465/194983336 ≈ 0.006844.

2. **Scheme with a positive symbol** D u_j = [25(u_{j+1} − u_{j−1}) − 12(u_{j+2} − u_{j−2})]/(2h), so ψ(x) = 25 sin x − 12 sin 2x = sin x (25 − 24 cos x) > 0 on (0, π) (the property that the paper's Remark 15 identifies as the reason the standard schemes behave well). For m = 16, θ = 1, ν = 0.4836, interval arithmetic gives M_{1,16} ∈ [0.0064057817713337, 0.0064057817713338] > 0; the same holds at θ = 1/2 and 1/4 with θν fixed.

So neither a positive symbol nor a small CFL number saves the conjecture in general.

## Proof

*Example 1.* Using Σ_{l} cos ξ_l = 0 and the symmetry ξ ↦ 2π − ξ (ψ is odd), formula (54) at j = m reduces (as in the paper's proof of Proposition 1, which works for any odd symbol) to

  M_{1,m} = −(2/(mθ)) F(θν),  F(a) = Σ_{j=1}^{k−1} (aψ(x_j) sin x_j − cos x_j)/(1 + a²ψ(x_j)²),  x_j = πj/k,  k = m/2.

(The step: a ψ² cos x/(1 + a²ψ²) = (cos x)/a − (cos x)/(a(1 + a²ψ²)), and Σ_{j=1}^{k−1} cos x_j = 0.) For m = 8 the three nodes are π/4, π/2, 3π/4 with ψ = (√2/2 + 1)/3, 1/3, (√2/2 − 1)/3. Adding the three fractions (exact_m8.py, sympy) gives the rational function above; the √2 terms cancel. Its sign for a > 0 is the sign of −(a⁴ − 24a³ − 126a² − 216a − 648), and Sturm root isolation shows a single positive root in (28, 29).

*Example 2.* verify.py evaluates (54) directly in rigorous interval arithmetic (mpmath.iv, 50 digits). It also builds the 16 × 16 matrices L and M = (I − θνL)^{−1}(I + (1−θ)νL) in floating point and checks that the first row of M agrees with (54), as a guard against a sign or orientation slip; the same check is done for Example 1.

## Remarks

* In both examples M also has negative entries elsewhere (smallest entries −0.033 and −0.084), so these schemes are still not positivity preserving for those parameters. Only the specific claim M_{1,m} < 0 fails; the paper's conclusion that positivity fails for even m may still hold for these schemes.
* The standard maximal-order centered schemes seem to satisfy the conjecture: numerically F > 0 on a grid of a ∈ [10⁻³, 10⁵] for orders 2 to 24 with m ≤ 158, for orders 4, 6, 8, 12, 20 with m ≤ 398, and for the Tam–Webb 7-point DRP scheme with m ≤ 398 (fdp.py, drp.py). A proof for those schemes stays open; the integrated-kernel argument used for the spectral case fails for orders 4 and higher.
* Among schemes ψ = sin x + β sin 2x, numerical scans find failures for β ≤ −0.37 (positive symbol, failures appear only for larger m as β rises towards −0.36) and for β ≥ 0.6; the standard 4th-order scheme has β = −1/8.

## Earlier claims

None found. The paper has only arXiv v1 and no journal version was found. Google DeepMind's formal-papers-2021 formalization lists the conjecture as open; GitHub code search (including the solved-conjecture repositories), Zenodo and web searches found nothing on it.

## Lean check

`CenteredFD.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound).

* **Checked:** the matrix M = (I − θνL)^{−1}(I + (1−θ)νL) is defined for every centered scheme and every grid, I − θνL is shown to be invertible, and formula (54) is proved in general (`formula54`). Remark 16 is stated as `Conjecture` and refuted (`conjecture_false`). For Example 1 the closed form is proved (`example1_value`), together with the single sign change at some a\* between 28 and 29: the entry is negative for θν < a\* and positive for θν > a\* (`example1_sign`). The value at θ = 1, ν = 57 is `example1_57`. For Example 2, the symbol is positive on (0, π) (`symb₂_pos`), and M_{1,16} > 0 at θν = 0.4836 for every θ > 0 (`example2_pos`), using exact rational arithmetic.
* **Assumed:** nothing.
* **By hand or by script:** the decimal values in Example 2, the numerical scans in the remarks, and the search for earlier claims.
