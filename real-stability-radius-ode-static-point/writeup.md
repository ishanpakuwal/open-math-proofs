# The real stability radius ODE can converge to a static point

**AI-assisted proof (Claude)**

**Source.** N. Guglielmi, M. Gürbüzbalaban, T. Mitchell and M. L. Overton, "Approximating the real structured stability radius with Frobenius-norm bounded perturbations", SIAM J. Matrix Anal. Appl. 38 (2017); arXiv 1702.02486 (v1 only), Section 3.1. On real p × m matrices E with ‖E‖_F = 1 they study the ODE (21)

  Ė = Re(u v*) − ⟨E, Re(u v*)⟩ E,  u = (I − εED)^{−T} Bᵀ y, v = (I − εDE)^{−1} C x,

where (λ, x, y) is a rightmost eigentriple of M(εE) = A + B εE (I − εDE)^{−1} C, normalised so that y*x > 0 ("RP-compatible"). Theorem 3.5 splits the equilibria into first-order optimal points (E = Re(uv*)/‖Re(uv*)‖) and **static points**, where Re(uv*) = 0. After Example 2.11 (a static point at which λ is controllable and observable) the authors write: "However, we do not know whether it is possible for the solution of the ODE to converge to a static point if it is not initialized there."

**Answer: yes, and from an open set of starting points.** This matters because a method built on this ODE can then stall at the static point and underestimate the spectral value set abscissa, from an open set of starts and not only from a special one. The example is small: C has one row (m = 1), so E is a 2-vector, and there is no D term (D = 0).

## The example

n = 3, p = 2, m = 1, D = 0, ε = 1:

  A = [[0, 1, 0], [−2, 0, −1], [0, 0, −1]],  B = [[0, 0], [1, 1], [0, 1]],  C = [1, 0, 1].

Write E(θ) = (cos θ, sin θ)ᵀ and E* = E(0).

1. **The rightmost eigenvalue at E*.** M(E*) = A + B E* C = [[0, 1, 0], [−1, 0, 0], [0, 0, −1]], with eigenvalues i, −i and −1. So in the closed upper half plane the rightmost eigenvalue λ* = i is unique and simple. By continuity this stays true for E near E*.
2. **E* is a static point.** Take x = (1, i, 0)ᵀ and y = (1, i, 0)ᵀ. Then M(E*)x = ix, y*M(E*) = iy*, and y*x = 2 > 0. So u = Bᵀy = (i, i)ᵀ, v = Cx = 1, and Re(uv*) = 0.
3. **E* is a strict local maximum of Re λ on the unit circle.** Let λ(θ) be the eigenvalue of M(E(θ)) that continues λ* = i. Differentiating the characteristic polynomial implicitly gives λ'(0) = −i/2 and λ''(0) = −1/2 − i/4. So (Re λ)'(0) = 0 and (Re λ)''(0) = −1/2 < 0.
4. **Convergence.** On the circle, write g(θ) = Re λ(θ). By the paper's formula (17), along any path Re λ̇ = (ε / y*x) ⟨Re(uv*), Ė⟩. With E = E(θ) this gives ⟨Re(uv*), E'(θ)⟩ = (y*x/ε) g'(θ). So (21) reduces to θ̇ = k(θ) g'(θ) with k = y*x/ε > 0 continuous near 0. By step 3, g' > 0 on (−δ, 0) and g' < 0 on (0, δ) for some δ > 0. So every solution started with θ(0) ∈ (−δ, δ) moves monotonically towards 0 and stays in (−δ, δ); its limit is a zero of g' there, which must be 0. Hence E(t) → E*, a static point, for every start E(θ₀) with 0 < |θ₀| < δ. ∎

## Remarks

- At E*, Re λ = 0, but the true ε-spectral-value-set abscissa for ε = 1 is larger. Numerically the maximum of Re λ over the unit circle is about 0.30, at E ≈ (0.478, 0.878). So a run of the ODE from a start with θ₀ ∈ [−1, 0.5] stalls at Re λ = 0. At the level of the stability radius computation, it would suggest that ε = 1 is the boundary value when it is not.
- Numerics (`code/simulate.py`, scipy, rtol 1e-10): starts at θ₀ = ±0.2, ±0.5 and −1.0 all converge to E* = (1, 0) with λ → i. Starts at θ₀ = 1.0, ±2.0 and 3.0 converge to first-order optimal points elsewhere.
- How it works: Re λ is a smooth function of the ambient matrix F = εE. The design makes F* = εE* a critical point of F ↦ Re λ in the whole space (that is exactly Re(uv*) = 0), and a local maximum along the sphere. A gradient-like flow on the sphere is then attracted to it. Static points that are local maxima on the sphere are therefore stable equilibria.
- `code/verify.py` (sympy) checks steps 1 to 3 exactly.

## Lean

`lean/StaticPoint.lean` (Lean 4.36 with Mathlib, standard axioms only, no `sorry`) checks the whole result, existence for all time included. Main statement `GGO.static_point`:

- Re(uv*) = 0 at E* (`G_Estar`).
- There is δ > 0 such that for every starting angle 0 < |θ₀| < δ there is a solution of (21) on the unit circle for all t ≥ 0 (`existence`; through the angle equation, a clamped globally Lipschitz field, Picard–Lindelöf on [−1, n + 1] and gluing).
- Every solution of (21) on the unit circle from such a start satisfies, for all t ≥ 0: E(t) ≠ E*; λ(E(t)) is an eigenvalue of M(E(t)) with positive imaginary part; it is a simple root of det(μI − M(E(t))); every other eigenvalue in the closed upper half plane has smaller real part. And E(t) → E* (`main`).

How the Lean defines (21): λ(E) is the implicit function of det(λI − M(E)) = 0 through (E*, i), from Mathlib's implicit function theorem. The eigenvectors x = x̃/‖x̃‖ and y = (s/(|s|‖w̃‖)) ỹ are explicit; `rp_compatible` proves that they are right and left eigenvectors, that ‖x‖ = ‖y‖ = 1 and that y*x is real and positive (Definition 3.2). Then u = Bᵀy, v = Cx and V(E) = Re(uv*) − ⟨E, Re(uv*)⟩E. Also in the file: `local_existence` (V is C¹ near E*).

## Claims search (1 Jan 2027)

- arXiv 1702.02486 has only v1. The SIMAX version is the same paper (OpenAlex W2588512111).
- OpenAlex: all 12 citers listed by title. Read: Guglielmi–Lubich, "Matrix nearness problems and eigenvalue optimization" (arXiv 2503.14750; cites GGMO17 only for the initialisation) and Katewa–Pasqualetti 1810.10578 (real stability radius of sparse systems). Neither discusses static points.
- The arXiv sources of four more citers (2105.01001, 1707.02497, 2109.00974 and 2503.14750) do not mention static points.
- We found no earlier answer. No hits in GitHub code search for the arXiv id, in issue search ("stability radius" Overton), in the omar7550 and 12fn READMEs, or in a web search of the wording.
