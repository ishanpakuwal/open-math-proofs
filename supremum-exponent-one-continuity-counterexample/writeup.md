# Exponent one with vanishing constant does not control the supremum (Li–Pillai–Wolpert conjecture)

**AI-assisted proof (Claude)**

**Question.** W. V. Li, N. S. Pillai and R. L. Wolpert, "On the supremum of certain families of stochastic processes", Statist. Probab. Lett. 80 (2010) 916–921, [arXiv:0812.4062](https://arxiv.org/abs/0812.4062).

Their Theorem 1 concerns centred L² processes X^ε on a metric space (T, d). It assumes three things:
1. E(X^ε\_{t\_0})² → 0;
2. E|X^ε\_t − X^ε\_s|^β ≤ B\_ε d(s,t)^{1+α}, with α, β > 0 and B\_ε → 0;
3. an entropy condition Σ\_n |H\_n| 2^{−(1+γ)n} < ∞ for some γ < α.

It concludes that P(sup\_T |X^ε\_t| < δ) → 1 for every δ > 0. After recalling that α > 0 is needed in Kolmogorov's criterion, they write: "We believe that the condition α > 0 in equation (2) cannot be relaxed and state this a conjecture." The conjecture: the theorem "is not true if hypothesis (2) is replaced by E|X^ε\_t − X^ε\_s|^β ≤ B\_ε d(s,t)." Their own example, the indicator of t < U ≤ t + ε, gives only min(ε, |t−s|)-type bounds, not B\_ε|t−s| with B\_ε → 0.

**Result.**
- (a) *Intended reading: true.* On T = [0, 1] with d(s,t) = |t − s|, fix any β > 1. There are centred processes X^ε with E(X^ε\_{t\_0})² → 0 and E|X^ε\_t − X^ε\_s|^β ≤ C\_β ε^β |t − s| for all s, t, yet sup\_t |X^ε\_t| ≥ 1 almost surely. On [0, 1] the entropy condition holds for every γ > 0, as the paper notes with the dyadic partitions.
- (a′) *For β ≤ 1 the conclusion holds on [0, 1], for separable versions.* Take any finite set t'\_0 < t'\_1 < … < t'\_k in [0, 1] containing t\_0. Since x ↦ x^β is subadditive for β ≤ 1, max\_j |X\_{t'\_j} − X\_{t\_0}|^β ≤ (Σ\_j |X\_{t'\_j} − X\_{t'\_{j−1}}|)^β ≤ Σ\_j |ΔX|^β, whose expectation is ≤ B\_ε Σ\_j |Δt| ≤ B\_ε. Along an increasing sequence of finite sets exhausting a countable separating set, monotone convergence gives E sup\_t |X^ε\_t − X^ε\_{t\_0}|^β ≤ B\_ε → 0. So P(sup|X^ε| ≥ δ) → 0, using hypothesis 1 for X^ε\_{t\_0}. (The paper's own chaining also needs a separable version.) On [0, 1] this gives a full answer: the conjecture holds exactly for β > 1.
- (b) *Literal reading: false.* Suppose "replaced" keeps hypothesis (3) with some γ < α = 0. Then the theorem remains true: the paper's chaining proof goes through unchanged with α = 0 (details below). Such spaces have entropy dimension below 1, for example Cantor-type sets.

So the exponent-one condition fails exactly where the paper's intuition points, on intervals, but not on "thin" spaces.

**Construction for (a).** Let U be uniform on [0, 1] and ξ = ±1 with equal probability, independent of U. Let N = ⌈1/ε⌉ and φ\_n(t) = max(0, 1 − 2ⁿ|t − U|), a tent of half-width 2^{−n} centred at U. Put
  X^ε\_t = ξ · ε · Σ\_{n=1}^{N} φ\_n(t).
- Centred, because of ξ. sup\_t |X^ε\_t| ≥ |X^ε\_U| = εN ≥ 1.
- Fixed point: |X^ε\_{t\_0}| ≤ ε · log₂(1/|t\_0 − U|), so E(X^ε\_{t\_0})² = O(ε²) → 0.
- Increments: fix s < t with h = t − s, and let m = log₂(1/h). Let A\_n be the event that s or t lies within 2^{−n} of U. Then P(A\_n) ≤ 4·2^{−n} and the events are nested. Since |φ\_n(t) − φ\_n(s)| ≤ min(1, 2ⁿh)·1\_{A\_n}, with K the largest n for which A\_n holds,
  |X\_t − X\_s| ≤ ε Σ\_{n≤K} min(1, 2ⁿh) ≤ ε·2^{K+1}h if K ≤ m, and ≤ ε(K − m + 2) if K > m.
  Hence
  E|X\_t − X\_s|^β ≤ Σ\_{K≤m} 4·2^{−K} ε^β (2^{K+1}h)^β + Σ\_{K>m} 4·2^{−K} ε^β (K−m+2)^β.
  For β > 1 the first sum is geometric with ratio 2^{β−1}, so it is ≤ C ε^β h^β 2^{m(β−1)} = C ε^β h. The second is ≤ 2^{−m} ε^β Σ\_j 4·2^{−j}(j+2)^β = C' ε^β h.
- So hypothesis (2′) holds with B\_ε = C\_β ε^β → 0, while sup|X^ε| ≥ 1 for every ε.

The supremum is large because about 1/ε scales each contribute ε, at a random point. Each scale costs only ε^β h in L^β, and since β > 1 the costs Σ ε^β = ε^{β−1} → 0 while the heights Σ ε = 1 do not.

**Proof of (b).** The paper's proof bounds P(sup|X\_t − X\_{t\_0}| ≥ δ/2) ≤ Σ\_n Σ\_{(u,v)∈H\_n} P(|X\_u − X\_v| ≥ δ\_n), with Σ δ\_n ≤ δ/2. With exponent 1, Markov's inequality gives at most Σ\_n |H\_n| B\_ε 6·2^{−n} δ\_n^{−β}. Take δ\_n = c 2^{γn/β} with γ < 0 (c small, so that Σδ\_n ≤ δ/2). The sum is B\_ε·6c^{−β} Σ\_n |H\_n| 2^{−(1+γ)n} → 0. This is the paper's argument with α = 0.

**Checks.** `scripts/check.py` computes E|X\_t − X\_s|^β exactly (Gauss–Legendre quadrature, with breakpoints at all tent kinks) for β ∈ {1.5, 2, 4}, ε down to 0.01, and h from 0.3 down to 10⁻⁸. The ratio sup\_{s,t} E|ΔX|^β/(h ε^β) stabilises at about 15.6, 20.6 and 431 respectively, so B\_ε ≍ ε^β, while sup X = εN ≥ 1.

**Lean.** `lean/ExponentOneSupremum.lean` (515 lines, Lean 4.36 with Mathlib, standard axioms only).
- `LPW.main` proves part (a) in full, for every real β > 1. It uses the explicit probability space Ω = [1/2, 1] × {±1} with the uniform measure, so E f = ∫\_{1/2}^1 (f(+1,u) + f(−1,u)) du. The centre U is uniform on [1/2, 1] rather than [0, 1], so that X^ε\_0 ≡ 0 at t₀ = 0. For each ε > 0 the theorem gives, with N = ⌈1/ε⌉:
  - X^ε is centred;
  - E(X^ε\_0)² = 0;
  - E|X^ε\_t − X^ε\_s|^β ≤ K ε^β |t − s| for all s, t ∈ [0, 1], with one constant K = K(β);
  - at every outcome, some t ∈ [0, 1] has |X^ε\_t| ≥ 1.

  `LPW.B_tendsto` shows that K ε^β → 0.
- The Lean increment bound (`LPW.increment`) takes a slightly different route from the nested-event argument above. For each scale, ∫|Δ\_n|^β ≤ min(1, 2ⁿh)^β · 4·2^{−n}, because Δ\_n vanishes off two balls of radius 2^{−n}. A weighted Hölder inequality with weights 2^{−|n−m|/(2β)} then sums these bounds with a constant that does not depend on N.
- `LPW.small_beta` proves the finite-level part of (a′) for any process on any probability space, when 0 < β ≤ 1. At each dyadic level K, one random variable S dominates |X\_{l/2^K} − X\_0|^β for all l ≤ 2^K, and E S ≤ B. Hence P(max\_l |X\_{l/2^K} − X\_0| ≥ δ) ≤ B/δ^β, uniformly in K.
- Done by hand, not in Lean:
  - passing from the dyadic levels to sup\_T, which uses continuity from below and a separable version;
  - part (b).

Size: very small.

**Earlier claims.** None found. Searched:
- OpenAlex: 0 citers;
- GitHub issue, README and code searches for the id and the authors;
- He's index; DataCite;
- web search.

We could not read the journal version (Warwick WRAP copy).
