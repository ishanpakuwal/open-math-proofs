# Mixing time of the Gibbs sampler for crossed random effects: the Papaspiliopoulos–Roberts–Zanella conjecture holds for K ≤ 4 and fails for every K ≥ 5

**AI-assisted proof (Claude)**

**Source.** O. Papaspiliopoulos, G. O. Roberts and G. Zanella, "Scalable inference for crossed random effects models", Biometrika 107 (2020) 25–40, [arXiv:1803.09460](https://arxiv.org/abs/1803.09460), Section on balanced levels designs.

Model: y = μ + Σ\_{k=1}^K a^{(k)}\_{i\_k} + ε, ε ∼ N(0, 1/τ₀), a^{(k)}\_j ∼ N(0, 1/τ\_k) i.i.d., flat prior on μ; the Gibbs sampler updates μ, a^{(1)}, …, a^{(K)} in turn (each factor as one block). A design has *balanced levels* if every level j of every factor k carries N/I\_k observations. Their Theorem (balanced levels) gives the lower bound 1 + max\_k Nτ₀/(I\_kτ\_k) for the mixing time, and they prove equality for K = 2. They then write:

> "A conjecture we make in this paper is that 1 + max\_{k=1,…,K} Nτ₀/(I\_kτ\_k) is the mixing time of the Gibbs sampler also for K > 2. We have experimented numerically quite extensively … and we have not been able to find a counter-example."

In rate form (mixing time = 1/(1 − rate)), the conjecture says the Gibbs rate is max\_k ρ\_k, ρ\_k = Nτ₀/(Nτ₀ + I\_kτ\_k).

**Result.** The conjecture is true for K ≤ 4 and false for every K ≥ 5.

- **Theorem 1 (K ≤ 4).** For every balanced-levels design with K ≤ 4 factors, every τ₀, τ\_k > 0 and any update order, the Gibbs rate equals max\_k ρ\_k. So the mixing time is exactly 1 + max\_k Nτ₀/(I\_kτ\_k).
- **Theorem 2 (K ≥ 5).** For every K ≥ 5 there are balanced-levels designs where the rate is strictly larger than max\_k ρ\_k. If all K factors induce the same partition and all ρ\_k = ρ, then as ρ → 1, (true mixing time)/(conjectured mixing time) → 1/(1 − cos(2π/K)). This limit is 1.447 for K = 5 and 2 for K = 6, and it grows like K²/(2π²), so the ratio is unbounded over K. K = 4 is the borderline case, where the limit is exactly 1.
- **Exact instance.** K = 5 factors with 2 levels each, N = 2 observations at the cells (1,1,1,1,1) and (2,2,2,2,2), τ₀ = τ\_k = 1. Then ρ\_k = 1/2, and the Gibbs operator has characteristic polynomial z²(2z − 1)⁵(32z⁴ − 49z³ + 31z² − 9z + 1)/1024. The quartic has a certified pair of roots of modulus 0.54374… > 1/2, so the mixing time is 2.19… instead of 2.

**Setting of the proofs.** By the paper's multigrid theorem, the chain of factor means and the chain of residuals δa are independent Markov chains. The rate of the means chain is max\_k ρ\_k (their Proposition). So everything rests on the residual chain. Let V\_k be the functions on the N observations that are constant on the levels of factor k and sum to zero, let Π\_k be the orthogonal projection onto V\_k, and put y\_k = Z\_k δa^{(k)} ∈ V\_k (Z\_k is injective). From the full conditional of a^{(k)}, the deterministic part of one update is y\_k ← −ρ\_k Π\_k Σ\_{j≠k} y\_j. The means of the other factors and μ are constant vectors, which Π\_k removes. So an eigenvalue λ ≠ 0 of one sweep satisfies

  λ y\_k = −ρ\_k Π\_k( Σ\_{j<k} λ y\_j + Σ\_{j>k} y\_j ),  k = 1, …, K.

**Proof of Theorem 1.**
1. *Twist.* Pick μ with μ^K = λ and put y\_j = μ^j g\_j. Then μ^K g\_k = −ρ\_k Π\_k Σ\_{m=1}^{K−1} μ^m g\_{k+m}, with indices taken mod K.
2. *Average.* Take the inner product with g\_k (Π\_k is self-adjoint and Π\_k g\_k = g\_k), divide by ρ\_k and sum over k. With Σ‖g\_k‖² = 1, u = Σ‖g\_k‖²/ρ\_k ≥ 1/max ρ\_k, and c\_m = Σ\_k⟨g\_{k+m}, g\_k⟩ = Σ\_r w\_r ζ^{rm} (discrete Fourier transform, ζ = e^{2πi/K}, w\_r = ‖ĝ\_r‖² ≥ 0, Σ w\_r = 1), this gives λu = −Σ\_r w\_r Σ\_{m=1}^{K−1}(μζ^r)^m. Dividing by λ: −u = Σ\_r w\_r q(s\_r), where q(s) = s + … + s^{K−1} and s\_r runs over the K roots of s^K = σ := 1/λ. Here |σ| > 1 because the sampler converges.
3. *Planar lemma.* Write T = |σ| = R^K and σ = Te^{iθ}. Then q(s\_r) = T e^{iθ} p(x\_r), where x\_r = 1/s\_r are the K roots of x^K = ρ^K ε, with ρ = 1/R < 1, ε = e^{−iθ} and p = q. So −T lies in the closed hull of the q(s\_r) exactly when −ε lies in the closed hull of the p(x\_r).

   **Lemma.** For K ∈ {2, 3, 4}, 0 < ρ < 1 and |ε| = 1, the point −ε is not in the closed convex hull of {p(x\_r)}.

   *Proof.* For ρ → 0 all p(x\_r) → 0, so −ε is outside. The points p(x\_r) are the image of the circle |x| = ρ under a Möbius map, so they are in convex position and the edges join consecutive roots. Following a path in the connected parameter set (ρ, ε), −ε can enter the closed hull only by lying on an edge. So it is enough to show that −ε never lies on an edge. Parametrise an edge by the pair x = ρe^{i(χ∓π/K)} (then ε = −e^{iKχ}) and the point (1+τ)/2 along it, τ ∈ [−1, 1]. After multiplying by e^{−iKχ}, "−ε lies on the edge" becomes f(z) := 1 + Σ\_{m=1}^{K−1} ρ^{K−m} z^m (cos(mπ/K) + iτ sin(mπ/K)) = 0 for some z = e^{−iχ} on the unit circle. Such a z is a common root of f and f*(z) = z^{K−1}\overline{f(1/\bar z)}, so the resultant Res\_z(f, f*) vanishes. Exactly (sympy, resultants.py):
   - K = 2: (ρτ − 1)(ρτ + 1), which is nonzero.
   - K = 3: −(ρ − 1)·H₃(ρ, τ²)/16.
   - K = 4: (ρ − 1)²(ρ + 1)²(ρ²τ² + ρ² − 2)·H₄(ρ, τ²)/8. The factor ρ²τ² + ρ² − 2 is negative.

   Here H₃ and H₄ are positive on (0,1) × [0,1]. Both are quadratics As² + Bs + C in s = τ² ∈ [0,1], and the vertex −B/(2A) is ≥ 1:
   - H₃: A = 9ρ⁴(1+ρ) and −B − 2A = 12ρ²(2 + 2ρ + ρ² − 2ρ³) > 0;
   - H₄: A = ρ⁴(1+ρ⁴) and −B − 2A = 4ρ²(1+ρ²)(1 + 2ρ² − ρ⁴) > 0.

   So H decreases in s on [0,1], and H(ρ, s) ≥ H(ρ, 1). The values at s = 1 are H₃(ρ,1) = 16(1−ρ)(1+ρ−ρ²)(1+ρ+ρ²) > 0 and H₄(ρ,1) = 4(1−ρ)²(1+ρ)²(1+ρ²)² > 0. So for K = 2, 3, 4 the resultant never vanishes, and −ε never lies on an edge. ∎

4. *Conclusion.* Σ\_r q(s\_r) = 0, so 0 lies in the hull, and so does −u. If u ≥ T, then −T would lie in the hull too, which the Lemma excludes. Hence u < T, so 1/max ρ\_k ≤ u < 1/|λ| and |λ| < max ρ\_k. This is strict: for K ≤ 4 every eigenvalue of the residual chain is strictly smaller in modulus than the rate of the means chain. That is exactly the "missing step" the authors name (the residual chain always mixes faster), and it holds for every K ≤ 4 and fails for K ≥ 5. ∎

   **Corollary (collapsed sampler).** The paper takes the rate of the collapsed (blocked) Gibbs sampler to be the rate of {δa(t)} (its means chain has rate 0). If so, then for K ≤ 4 the collapsed sampler is strictly faster than the plain Gibbs sampler on every balanced-levels design, which is the consequence the authors expected from the conjecture. For K ≥ 5 it is still never slower, since the plain rate is max(max ρ\_k, residual rate). But in the confounded examples of Theorem 2 the two rates coincide, so strict improvement fails there.

   The Lemma fails for K = 5: the K = 5 resultant vanishes inside the domain, for example at ρ ≈ 0.824, τ ≈ −0.954.

**Proof of Theorem 2.** When all factors induce the same partition, every Π\_k is the same projection, and the sweep acts on each residual coordinate as the recursion v\_k^{new} = (1 − ρ\_{k−1})v\_{k−1}^{new} + ρ\_k v\_k^{old}. Here v\_k is Σ\_{j≠k} √ρ\_j x\_j in normalised coordinates. Its eigenvalues solve Π\_k(z − ρ\_k) = z^{K−1}Π\_k(1 − ρ\_k), with the root z = 1 excluded because it breaks the invariant Σ√ρ\_j x\_j = (1 − ρ\_K)v\_K. For K = 2 this gives the paper's ρ₁ρ₂. Now take all ρ\_k = ρ, ε = 1 − ρ and z = 1 − εw. The equation becomes (1 − w)^K = (1 − εw)^{K−1}. At ε = 0 its roots are w = 1 − ω with ω^K = 1, and they are simple, so for ω ≠ 1 the implicit function theorem gives |z| = 1 − ε(1 − cos(2π j/K)) + O(ε²). The worst root (j = 1) gives mixing time ε⁻¹/(1 − cos(2π/K)) · (1 + O(ε)), against the conjectured ε⁻¹. The ratio exceeds 1 exactly when cos(2π/K) > 0, that is K ≥ 5. High-precision roots agree: at ε = 10⁻⁶ the ratio is 1.44721 for K = 5, 1.99999 for K = 6, 2.65597 for K = 7 and 3.41421 for K = 8. The failure is not confined to identical factors: adding one full 2⁶ factorial to 256 copies of the confounded design (K = 6, N = 576, ρ\_k = 1/2) gives rate 0.551 (floating point).

**Lean.** In progress: a Lean check of the exact K = 5 instance is being written and is not yet in this folder. Theorem 1 and the asymptotics of Theorem 2 are by hand, with exact algebra in the scripts.

**Checks.**
- check.py: the exact K = 5 instance (Gibbs operator, characteristic polynomial, certified root box).
- resultants.py: the edge resultants for K = 2, 3, 4.

**Earlier claims.** None found: our own results, the MathNotSlop README, preprint indexes, OpenAlex citers (47; sources of 11 closest read, incl. the same authors' 2103.10875, which treats K = 2 and random designs only), OpenAlex topic search, DataCite, GitHub issues and code search. Biometrika journal text unread (we could not open the OUP page).
