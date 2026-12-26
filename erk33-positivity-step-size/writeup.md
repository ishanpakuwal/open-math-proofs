# Which three-stage, third-order explicit Runge–Kutta methods have positivity step-size coefficient 1

**AI-assisted proof (Claude)**

**Source.** I. Fekete, D. I. Ketcheson, L. Lóczi, *Positivity for convective semi-discretizations*, arXiv:1610.00228 (v2, Feb 2017); J. Sci. Comput. 74 (2018) 244–266. Section 4.1, **Conjecture 1**: all generic ERK(3,3) methods (Case I, tableau (25)) with (α, β) in the bow-tie region

  B = {1/2 ≤ α < 2/3, 2/3 ≤ β ≤ 1 − α/2} ∪ {2/3 < α ≤ 1, 1 − α/2 ≤ β ≤ 2/3}

have positivity step-size coefficient γ = 1. The authors checked a grid of parameter points and wrote that "proving the full conjecture would require a significant amount of work". They proved it at the single point (α, β) = (1/2, 3/4) (Proposition 3).

**Result.** Conjecture 1 is true. Together with the paper's necessary conditions, this gives an exact description: **a Case I ERK(3,3) method has γ = 1 if and only if (α, β) ∈ B.**

**What kind of proof.** The reduction is a short hand argument. The final step is a finite check on 37 explicit rational functions of (α, β), done in exact rational arithmetic by `verify.py`.

## Setting (from the paper)

The method is applied to u_k′ = q_k(u)(u_{k−1} − u_k) with q_k ≥ 0. One step gives u_k^{n+1} = P₀(ξ)u_k + P₁(ξ)u_{k−1} + P₂(ξ)u_{k−2} + P₃(ξ)u_{k−3}. Here ξ = (x, y, z, u, v, w) collects the six numbers Δt·q/Δx at the stages and cells involved, as in the paper's (22)–(23). The step-size coefficient (Definition 1) is

  γ = sup{δ ≥ 0 : P_i(ξ) ≥ 0 for all i and all ξ ∈ [0, δ]⁶}.

Proposition 1 of the paper gives γ ≤ 1 for every ERK(3,3) method, because the radius of absolute monotonicity of a third-order stability polynomial is at most 1. So γ = 1 is equivalent to

  P_i ≥ 0 on [0, 1]⁶ for i = 0, 1, 2, 3.   (★)

## Step 1: the polynomials are multilinear

Every monomial of every P_i contains each of the six variables at most once. Each factor ξ^j_l enters through one stage j in one cell l, and a product along the Runge–Kutta recursion never uses the same stage in the same cell twice. This is visible in the paper's formula (22), and `verify.py` re-derives P₀, …, P₃ symbolically and checks it.

A multilinear polynomial is affine in each variable separately, so its minimum over a box is attained at a vertex. Hence

  (★) ⟺ P_i(ξ) ≥ 0 at the 64 vertices ξ ∈ {0, 1}⁶, for i = 0, 1, 2, 3.

(The authors already evaluated the P_i at all 64 vertices, but only to derive the necessary conditions (27) that define B. Multilinearity makes these vertex conditions sufficient too.)

## Step 2: the vertex values

At the 64·4 vertex evaluations, P_i takes 37 distinct nonzero values. Each is a rational function of (α, β) with denominator a constant times αᵃβᵇ(α − β)ᶜ (listed in `verify_output.txt`). For example, 1/(6α), (2α − 1)/(6α), (2 − 3β)/(6(α − β)) and (α + 2β − 2)/(6(α − β)) are the ones the paper uses to derive B. P₃ = xuw/6 is plainly non-negative.

The closure of B is the union of two closed triangles:
- R₁, with corners (1/2, 2/3), (1/2, 3/4), (2/3, 2/3);
- R₂, with corners (2/3, 2/3), (1, 1/2), (1, 2/3).

On the interior of each triangle α, β > 0 and α − β has constant sign (negative on R₁, positive on R₂). So each denominator has constant sign there. For each of the 37 values and each triangle, `verify.py` multiplies the numerator by that sign and writes the resulting polynomial (degree ≤ 3) in Bernstein form on the triangle, in exact rational arithmetic. Where a Bernstein coefficient is negative, it subdivides the triangle (at most 6 levels). All final Bernstein coefficients are ≥ 0, which certifies that every vertex value is ≥ 0 on R₁ ∪ R₂, hence on B.

(Several values vanish at corners of the triangles, such as (2α − 1)/(6α) at α = 1/2. So the bounds are tight and the region B cannot be enlarged, matching the paper's necessity argument.)

By Step 1, (★) holds for every (α, β) ∈ B, so γ ≥ 1, and with γ ≤ 1, **γ = 1**. ∎

**Necessity** (the paper, Section 4.1): outside B some vertex value is negative (the five evaluations quoted before (27)). So P_i is negative somewhere in [0, 1]⁶, which means γ < 1.

## Checks (`verify.py`, output in `verify_output.txt`)

- The tableau satisfies the four third-order conditions (exact).
- P₀, …, P₃ are multilinear, and P₃ = xuw/6. The vertex values quoted in the paper, P₂(0,0,1,1,1,1) = 1/(6α), P₂(1,0,1,1,1,1) = (1/α − 1)/6, P₂(0,1,0,0,1,1) = (2α − 1)/(6α), P₂(1,1,1,1,1,0) = (2 − 3β)/(6(α − β)) and P₂(1,1,0,1,0,1) = (α + 2β − 2)/(6(α − β)), are reproduced. So are the explicit forms of 18P₀ and 6P₂ at (1/2, 3/4) from Proposition 3.
- Exact Bernstein certificate for all 37 vertex values on both triangles.
- Sanity check: 20,000 random (α, β) ∈ B and random ξ ∈ [0, 1]⁶ give min P_i ≈ 3·10⁻⁸ ≥ 0.

## Earlier work

No resolution found: web search; GitHub code search for the arXiv id and title; Zenodo. The journal version (J. Sci. Comput., online 19 April 2017) could not be opened from here. The arXiv v2 of 14 Feb 2017, two months earlier, still states it as a conjecture. D. Ketcheson's public repository ketch/high-order-RK-AI (realization/nonneg/LEADS.md, Dec 2026) cites this paper and notes that the P_i are multilinear, but it studies order barriers and does not mention Conjecture 1. Lean: see "Lean check" at the end.

## Lean check

File: [ERK33.lean](ERK33.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean ERK33.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** the whole conjecture (`conjecture_1`), and the converse description of when the coefficient equals 1 (`gamma_eq_one_iff`). The order conditions of the method are checked too (`order_conditions`).
- **Assumed:** Nothing beyond Mathlib.
- **By hand only:** nothing in the theorem.
