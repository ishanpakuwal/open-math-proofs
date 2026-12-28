# A strictly convex set in Hilbert space with a linear map to the plane that is not open on it

**AI-assisted proof (Claude)**

## Result

C. A. Akemann, G. C. Shell and N. Weaver, *Locally nonconical convexity* (J. Convex Anal. 8 (2001), 87–107; arXiv math/0005194), end of Section 4, pose this open problem:

> Let Q be a closed, bounded, strictly convex subset of a Hilbert space X and let T : X → Rⁿ be a bounded linear map. Is T|_Q : Q → T(Q) necessarily open?

They write that they believe finite-dimensionality of ker T is necessary in their theorems, "but we have not found a counterexample", and call this the most extreme case.

**The answer is no for every n ≥ 2.** There is one closed, bounded, strictly convex set Q in ℓ², with nonempty interior, such that for every n ≥ 2 the map T_n x = (x₀, …, x_{n−1}) from ℓ² onto Rⁿ is not open on Q. Moreover T_n|_Q has no continuous section T_n(Q) → Q, so the authors' motivating property fails as well.

For n = 1 the answer is yes, for every convex set in every real normed space (elementary; Repovš and Semenov, arXiv 0803.4254, Theorem 2.1, treat one-dimensional ranges for selections). In finite dimensions the answer is yes by Theorem 1 of the paper. So n = 2 is the first failure.

Everything above except the finite-dimensional remark is proved in Lean 4 with Mathlib: `LNC.akemann_shell_weaver` and `LNC.open_of_real` in `lean/NonOpen/Main.lean`. The only axioms used are propext, Classical.choice and Quot.sound.

## The set

Put s_n = 2⁻ⁿ and write u₊ = max(u, 0). For x in ℓ² and n ≥ 2 let

    h_n(x) = 2 s_n x₀ − s_n² + (s_n²/4)(1 − x_n) − x₁,
    G(x)   = x₀² − x₁ + Σ_{n≥2} [ s_n⁶ x_n² + s_n (h_n(x)₊)² ],
    Q      = { x : ‖x‖ ≤ 2 and G(x) ≤ 0 }.

The idea: in the plane of (x₀, x₁) the condition is x₁ ≥ x₀² up to small terms. The line x₁ = 2 s_n x₀ − s_n² is the tangent of this parabola at x₀ = s_n. The n-th penalty forces a point of Q close to the parabola near x₀ = s_n to have x_n close to 1, but costs nothing at the origin.

## Proof

**Closed and bounded.** On the ball ‖x‖ ≤ 3 the n-th term is at most 200 s_n, so the series converges uniformly and G is continuous there. Hence Q is closed, and it is bounded by definition.

**Strictly convex.** Let x ≠ y be in Q and z = ax + by with a, b > 0, a + b = 1. Each term of G is convex, so G(z) ≤ aG(x) + bG(y) ≤ 0.
- If x_j ≠ y_j for some j ≠ 1, the term x₀² or s_j⁶ x_j² makes the first inequality strict.
- Otherwise x and y differ only in coordinate 1. Then z₁ is larger than the smaller of x₁ and y₁. As a function of x₁ alone, −x₁ is strictly decreasing and every h_n is decreasing, so G(z) is strictly less than G at that endpoint.

In both cases G(z) < 0. Also ‖z‖ < 2, because balls in a Hilbert space are strictly convex. By continuity z is an interior point of Q.

**Points of Q.** The origin lies in Q, because h_n(0) = −s_n² + s_n²/4 < 0. For n ≥ 3 let p_n have coordinates x₀ = s_n, x₁ = s_n² + s_n⁶, x_n = 1 and all others 0. Then
- h_n(p_n) = −s_n⁶ < 0;
- for m ≠ n, h_m(p_n) = −(s_m − s_n)² + s_m²/4 − s_n⁶ < 0, because |s_m − s_n| ≥ s_m/2.

So G(p_n) = s_n² − (s_n² + s_n⁶) + s_n⁶ = 0. The norm is below 2, so p_n is in Q.

**The fibre over T(p_n) is far from the origin.** Let n ≥ 7 and let x in Q have x₀ = s_n and x₁ = s_n² + s_n⁶. Then G(x) ≤ 0 gives s_n (h_n(x)₊)² ≤ s_n⁶. If x_n ≤ 1/2, then h_n(x) ≥ s_n²/8 − s_n⁶ ≥ s_n²/10, so s_n⁵/100 ≤ s_n⁶ and s_n ≥ 1/100. This is false for n ≥ 7. Hence x_n > 1/2 and ‖x‖ > 1/2.

**Not open.** Fix m ≥ 2. For large n, T_m(p_n) = (s_n, s_n² + s_n⁶, 0, …, 0), which tends to 0 = T_m(0). The relatively open set {x in Q : ‖x‖ < 1/2} contains 0, but its image contains none of the points T_m(p_n) with n ≥ 7. So the image is not a neighbourhood of T_m(0) in T_m(Q).

**No continuous section.** If x is in Q and x₀ = x₁ = 0, then G(x) ≤ 0 forces every s_n⁶ x_n² to be 0, so x = 0. A section g therefore has g(0) = 0, while ‖g(T_m p_n)‖ > 1/2 for n ≥ 7. Since T_m p_n → 0, g is not continuous. ∎

**The case n = 1.** Let Q be convex, T : X → R bounded and linear, x in Q and U a neighbourhood of x in Q. If T(Q) has a value T(z) > T(x), then the segment from x to z lies in Q and its points near x lie in U, so T(U) contains an interval [T(x), T(x) + δ). The same holds on the other side. Values that are not taken on one side need nothing. So T(U) is a neighbourhood of T(x) in T(Q).

## Related work

- Repovš and Semenov, arXiv 0803.4254, Theorem 2.4: in every infinite-dimensional Banach space there is a convex compact set and a projection with one-dimensional kernel that has no continuous section on it. There the range is infinite-dimensional, and an infinite-dimensional compact set has empty interior, so it is not strictly convex. It does not settle the question above.
- We looked through the papers listed as citing the source, and searched GitHub, Zenodo records and the web on 28 December 2026. We found no earlier answer.
- W. Seredyński, *Some characterization of locally nonconical convex sets* (Czechoslovak Math. J. 54 (2004), 767–771), proves that being locally nonconical is equivalent to a second local condition, in every locally convex Hausdorff space. It does not treat linear images of the set or the question above.
- Two related papers could not be opened: G. C. Shell, *Further developments in the study of locally nonconical convexity* (World Scientific, 2003), and R. Grząślewicz and W. Seredyński, *Locally nonconical unit balls in Orlicz spaces* (Comment. Math. 47 (2007), 85–107). An earlier answer there cannot be excluded.
