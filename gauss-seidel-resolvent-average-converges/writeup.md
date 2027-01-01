# The Gauss–Seidel iteration for the resolvent average converges

**AI-assisted proof (Claude)**

**Source.** H. H. Bauschke, X. Wang, C. J. S. Wylie, *Fixed points of averages of resolvents: geometry and algorithms*, SIAM J. Optim. 22 (2012); arXiv 1102.1478, Remark 4.6 (open problems, m ≥ 3):

- Q1: is S = Fix T for the sweep T = J_m∘R_m∘⋯∘J_1∘R_1?
- Q2: can one give simple sufficient or necessary conditions for the convergence of the iteration of T when Fix T ≠ ∅?

For m = 2 the authors note that both have affirmative answers (Remark 4.7). Their introduction says of this Gauss–Seidel variant: "Numerical experiments illustrate that this heuristic algorithm performs very well; however, it still lacks a rigorous proof of convergence." Bauschke–Sarada–Wang, *On moving averages* (arXiv 1206.3610, J. Convex Anal. 21 (2014)), prove convergence only in the special case where every A_k = 0, and say that the general case was observed numerically without a proof.

## Setting

- A_1, …, A_m are maximally monotone on a real Hilbert space X; λ_k ∈ ]0,1[ with Σλ_k = 1; μ_k = 1 − λ_k.
- For x = (x_1, …, x_m) ∈ X^m, the step J_k∘R_k changes only coordinate k:
  x_k ← F_k(a_k(x)), where F_k = J_{μ_k^{-1}A_k} and a_k(x) = Σ_{j≠k} (λ_j/μ_k) x_j.
- S = ⋂_k Fix(J_k∘R_k), and T is the sweep over k = 1, …, m. The only property of F_k used below is firm nonexpansiveness: ‖F_k p − F_k q‖² ≤ ⟨p − q, F_k p − F_k q⟩.

## Theorem

(a) For every m, Fix T = S. (This answers Q1.)

(b) Let X be finite-dimensional and S ≠ ∅. Then for every starting point the iterates T^n x converge to a point of S, and so do the intermediate one-step states. Consequently Σ_k λ_k x_k^{(n)} converges to a fixed point of the resolvent average Σ_k λ_k J_{A_k}. In finite dimensions S ≠ ∅ is also necessary for convergence, since a limit of T^n x is a fixed point of the continuous map T, and Fix T = S.

(c) In every real Hilbert space X, if S ≠ ∅, then T^n x converges weakly to a point of S, for every m ≥ 2 and every starting point.

Together, (b) and (c) answer Q2: S ≠ ∅ suffices, with no further condition.

## Proof

**(a)** Coordinate k is changed only at step k, and no later step of the sweep touches it. If Tx = x, then the value written at step 1 must equal x_1, so step 1 fixes x. By induction, step k sees the state x and writes x_k, so every step fixes x, that is, x ∈ S. The converse inclusion S ⊆ Fix T is (65) in the source.

**Fejér monotonicity in the max-norm.** Fix z ∈ S and write u = x − z and R_z(x) = max_k ‖x_k − z_k‖. Since z_k = F_k(a_k(z)), step k replaces u_k by u_k⁺ = F_k(a_k(x)) − F_k(a_k(z)). Put a := a_k(x) − a_k(z) = Σ_{j≠k}(λ_j/μ_k) u_j. Firm nonexpansiveness gives

  ‖u_k⁺‖² ≤ ⟨a, u_k⁺⟩ ≤ ‖a‖ ‖u_k⁺‖,  hence ‖u_k⁺‖ ≤ ‖a‖ ≤ max_{j≠k} ‖u_j‖.   (1)

So R_z never increases at any step. Moreover:

(E) if ‖u_k⁺‖ = ‖a‖, then u_k⁺ = a (equality in Cauchy–Schwarz together with ‖u_k⁺‖² ≤ ⟨a, u_k⁺⟩);

(F) if some u_j with j ≠ k has ‖u_j‖ < R_z(x), then ‖a‖ < R_z(x), because the weights λ_j/μ_k are positive and sum to 1. If all ‖u_j‖ ≤ R and ‖a‖ = R > 0, strict convexity of the Hilbert norm forces all u_j (j ≠ k) to equal a.

**(b)** Iterates stay bounded by (1). Let x* be a cluster point of the sweep sequence x^{(n)} = T^n x. Because T is continuous, R_z(T^p x*) = lim_n R_z(x^{(n+p)}) = R* for all p, where R* = lim R_z(x^{(n)}).

Run the one-step dynamics from x*. Call a coordinate deficient at a given moment if its norm (of u) is < R*. Suppose that at some step s ≥ 1 the written value is deficient, in coordinate j. Until j is written again (exactly m steps later), every other coordinate is written once while j is deficient. By (F), each of those writes is deficient. Then j is written from deficient neighbours, and it is deficient too. So after step s + m every coordinate is deficient, and R_z < R* from then on. This contradicts R_z(T^p x*) = R* for all p. Hence every write has norm exactly R*.

If R* = 0 then x* = z ∈ S. Otherwise the first write (step 1, coordinate 1) has ‖u_1⁺‖ = R* ≥ ‖a‖ ≥ ‖u_1⁺‖, so ‖a‖ = R*. By (F), all u_j (j ≥ 2) equal a =: c, and by (E), u_1⁺ = c. After step 1 the state is y = z + (c, …, c). From y, step k sees a = c and must write a value of norm R*, so by (E) it writes c again. Thus y is fixed by every step, so y ∈ S by (a), and the rest of the first sweep leaves y unchanged, so T x* = y. Since T is continuous and x* is a cluster point of (x^{(n)}), y = T x* is also a cluster point of (x^{(n)}), and it lies in S.

Now apply (1) with z := y: R_y(x^{(n)}) is nonincreasing and tends to 0 along a subsequence, so x^{(n)} → y. The intermediate states converge too, because each step is continuous and fixes y.

Finally, x ∈ S means x_k = J_{A_k}(x̄) for all k, with x̄ = Σλ_j x_j: indeed the step equation μ_k(a_k(x) − x_k) ∈ A_k x_k reads x̄ − x_k ∈ A_k x_k. So x̄ = Σλ_k J_{A_k} x̄ is a fixed point of the resolvent average. ∎

**(c)** Fix z ∈ S and write u = x − z as before; R := lim R_z(x^{(n)}) exists by (1). Let w := min_{k≠j} λ_j/μ_k > 0.

1. *All writes have norm → R.* Take ε > 0 and n_0 such that R_z ≤ R + ε from step n_0 on. Suppose a write at step s ≥ n_0, in coordinate j, has norm ≤ R − δ. Every one of the next m − 1 writes (the other coordinates) averages a vector containing u_j with weight ≥ w, so it has norm ≤ (1 − w)(R + ε) + w(R − δ) = R + ε − w(δ + ε). The rewrite of j, m steps after s, averages only such vectors, so it obeys the same bound. After step s + m, R_z ≤ R + ε − w(δ + ε), which is < R once ε < wδ/(1 − w): a contradiction. So for every δ > 0, eventually every write has norm > R − δ, and every coordinate (being a recent write) has norm in (R − δ, R + ε].

2. *Coordinates become asymptotically equal and the steps asymptotically stationary.* At step k with weights p_j = λ_j/μ_k we have ‖u_k⁺‖ ≤ ‖a‖ ≤ R + ε and ‖u_k⁺‖ → R, so ‖a‖ → R. The variance identity Σ_j p_j‖u_j − a‖² = Σ_j p_j‖u_j‖² − ‖a‖² → 0 gives u_j − a → 0 for all j ≠ k (p_j ≥ w). Also ‖u_k⁺ − a‖² = ‖u_k⁺‖² − 2⟨a, u_k⁺⟩ + ‖a‖² ≤ ‖a‖² − ‖u_k⁺‖² → 0. At the previous step the old u_k was within o(1) of that step's average, as was its write, so the two averages differ by o(1) and u_k − a → 0 too. Hence max_{i,j}‖u_i − u_j‖ → 0 and every step moves the state by o(1), in norm.

3. *Weak cluster points lie in S.* Let B_k(y) := A_k(z_k + y) − μ_k(a_k(z) − z_k), which is maximally monotone with 0 ∈ B_k(0). The step gives μ_k(a − u_k⁺) ∈ B_k(u_k⁺), and by step 2 the left side → 0 strongly. If x^{(n_i)} ⇀ x̄, then by step 2 every coordinate of u at the nearby step-k state converges weakly to the same ū := x̄_1 − z_1, and in particular u_k⁺ ⇀ ū. Weak–strong closedness of gra B_k gives 0 ∈ B_k(ū) for every k, that is, μ_k(a_k(z) − z_k) ∈ A_k(z_k + ū). Since x̄ = z + (ū, …, ū) has a_k(x̄) − x̄_k = a_k(z) − z_k, this says x̄ ∈ S.

4. *Opial.* Steps 1–2 hold for every z ∈ S. The coordinates of x^{(n)} − z are asymptotically equal with norms → R_z, so Σ_k λ_k‖x_k^{(n)} − z_k‖² → R_z². So the Hilbert distance (weighted product norm) from x^{(n)} to every point of S converges, and all weak cluster points are in S. By Opial's lemma, x^{(n)} ⇀ some point of S. ∎

A by-product of step 2: for z, z′ ∈ S, z_i − z_j = z′_i − z′_j for all i, j, that is, S lies in z + {(c, …, c) : c ∈ X} for any z ∈ S.

## Lean

`lean/GaussSeidel.lean` (Lean 4.36, Mathlib; no sorry, axioms propext, Classical.choice, Quot.sound) proves (a) and (b) in the paper's own setting:

- `GS.main_resolvent`: E is a finite-dimensional real inner product space; m ≥ 2; each A_k is a monotone relation on E; λ_k > 0 with Σλ_k = 1 and μ_k = 1 − λ_k; F_k is a resolvent of μ_k⁻¹A_k, that is (F_k p, μ_k(p − F_k p)) ∈ A_k for every p; the step replaces x_k by F_k(Σ_{j≠k}(λ_j/μ_k)x_j). Conclusions: Fix T = S, and if S ≠ ∅ then T^n x converges to a point of S. Maximality is needed only for the existence of F_k, which is given.
- `GS.firm_of_resolvent`: such a resolvent is firmly nonexpansive.
- `GS.fix_iff`, `GS.converges`, `GS.main`: the same for any firmly nonexpansive F_k and general positive weights summing to 1.

Part (c), weak convergence in infinite dimensions, is by hand.

## Remarks

- The proof only uses that each F_k is firmly nonexpansive and that the weights are positive. Equivalently, the sweep is nonexpansive for the max-norm on X^m. Fejér monotonicity in that norm is the key, while the obvious weighted Euclidean norms fail (the sweep's operator norm exceeds 1 in them, for example 3.1 in the λ-weighted norm for some linear monotone examples).
- For subdifferentials A_k = ∂f_k, T is exact cyclic block minimisation of Φ(x) = Σλ_k f_k(x_k) + ½Σ_{i<j}λ_iλ_j‖x_i − x_j‖², whose minimisers are S. The theorem covers general maximally monotone A_k, where there is no potential.
- Whether Fix T = ∅ forces ‖T^n x‖ → ∞ is not addressed.

## Checks

- Linear monotone A_k (random symmetric psd plus skew, m = 3 to 5, dim 2 to 3): spectral radius < 1 in 20,000 trials.
- Pure rotations on ℂ (A_k = iθ_k), maximising the spectral radius over θ and λ by Nelder–Mead, m = 3 to 20: maximum 1, attained only as θ → 0. Products of sweeps with different θ per sweep also stay ≤ 1, consistent with the max-norm argument.
- Nonlinear: mixtures of disc projections and rotation resolvents, m = 3 to 5, 300 runs of 20,000 sweeps: last-sweep change ≤ 2.3e-16.

## Claims search (1 Jan 2027)

- Bauschke–Sarada–Wang 1206.3610 (2012/2014) settle only A_k = 0 and say the general case is unproved. Its citers were not listed (OpenAlex did not find the paper by title).
- GitHub code search for the id and for "resolvent average" "Gauss-Seidel"; issues; README search for the id; the READMEs of ml-optimization-frontiers, open-math-progress, MathNotSlop and open-math-proofs; He's index; OpenAlex, all 7 citers by title. Nothing was found.
- Not read: S. M. Moffat's UBC 2014 thesis *The resolvent average: an expansive analysis of firmly nonexpansive mappings and maximally monotone operators* (no full text reachable from here). It may discuss the Gauss–Seidel variant. Bartz–Bauschke–Moffat–Wang, *The resolvent average of monotone operators: dominant and recessive properties* (arXiv 1505.02718), does not mention it.
- Related general theory (not checked in detail): Gauss–Seidel and asynchronous iterations for block max-norm contractions (Bertsekas–Tsitsiklis). Here the maps are only nonexpansive, and convergence comes from the firm-nonexpansiveness argument above.
