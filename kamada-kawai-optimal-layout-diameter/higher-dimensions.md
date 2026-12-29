# Optimal graph layouts can be wider than twice the diameter in every dimension

**AI-assisted proof (Claude)**

**Lean status:** complete (`TwoD.two_diam_false_all` in `lean/TwoDiamFalseAll.lean`, for every r).

## Result
For every r ≥ 1 there is a connected graph G of diameter D such that every optimal Kamada–Kawai layout of G in ℝ^r, i.e. every minimiser of Σ\_{u<v} (|x\_u − x\_v|/d(u,v) − 1)², has two vertices more than 2D apart. So the 2D conjecture of Demaine, Hesterberg, Koehler, Lynch and Urschel (ICML 2021) fails in every dimension. The case r = 1 is in the main [write-up](writeup.md), which also proves the 18D theorem used below. Here r ≥ 2 and n = r − 1.

Write points of ℝ^r as (x₁, y) with y ∈ ℝⁿ; e₁ is the first unit vector, and w\_i are the coordinates of a unit vector w ∈ ℝⁿ.

## 1. The metric space
Let η > 0 be small (depending on n), and
δ = √2(1 + 1/(8n)), β = 1/(20n), b = √η, h = η/4, e = 1 − h.

The frame F is Y = 0, A\_i^± = (−(1−η), ±η e\_i), B\_i^± = (h, ±b e\_i) for i = 1..n, with Euclidean distances. Add two light points o, o′ with ρ(o,o′) = 1 and

| | Y | A | B |
|---|---|---|---|
| o | 1 | δη | 1 |
| o′ | 1 | 1 | e |

For small η this is a metric with largest value 1. The largest frame distance satisfies |A−B|² ≤ (1−η+h)² + (b+η)² = 1 − η/2 + O(η^{3/2}) < 1. The triangle inequalities that are not immediate: |A−A′| ≤ 2η ≤ 2δη; 1−δη ≤ 1−η ≤ |A−Y|, |A−B|; |B−B′| ≤ 2b; h ≤ |B−Y|, |A−B|.

Masses, with s > 0 small: Y has 1, the 2n points A have sδ²η² in total, the 2n points B have sβ in total, equally shared. A light point at x pays (|x|−1)² + sV(x), where (avg = mean over i and ±)

V\_o(x) = avg(|x−A|−δη)² + β avg(|x−B|−1)²,
V\_{o′}(x) = δ²η² avg(|x−A|−1)² + (β/e²) avg(|x−B|−e)².

## 2. Three facts about V, for η small
**(a)** V\_o(x) ≥ V\_o(−e₁) + c|x+e₁|² on the unit sphere, for some c > 0.
**(b)** V\_{o′}(x) ≥ V\_{o′}(e₁) + c|x−e₁|² on the unit sphere, for some c > 0.
**(c)** ∂\_r V\_o(−e₁) + ∂\_r V\_{o′}(e₁) < 0, where ∂\_r is the radial derivative.

Used below: for |t| ≤ X, √(X+t) + √(X−t) ≤ 2√X − t²/(4X^{3/2}) (all even Taylor terms after the first are negative). (★)

**Proof of (a).** Let x = (−cos θ, sin θ·w). Then |x−A\_i^±|² = η²(X ∓ 2y\_i) with X = 2+R, R = 2(1−η)(1−cos θ)/η², y\_i = sin θ·w\_i/η, and Σy\_i² ≥ κR with κ = max(0, (1+cos θ)/2). By (★), the mean of |x−A|/η is at most √X − κR/(2nX^{3/2}). Expanding the square,

[avg(|x−A|−δη)² − (value at −e₁)]/η² ≥ R·(1 − 2δ/(√X+√2) + δκ/(nX^{3/2})).

Put z = √(2/X) ∈ (0,1]. The bracket is 1 − (1+1/(8n))·(2z/(1+z) − κz³/(2n)), and 2z/(1+z) ≤ 1 − (1−z)/2. If θ ≤ 0.6 then κ ≥ 0.9, and since 1−z+z³ ≥ 0.61 on [0,1], the inner factor is at most 1 − 0.27/n. If θ > 0.6 then z is tiny for small η and the inner factor is at most 0.6. In both cases the bracket is at least 0.1/n. So the A part grows by at least (0.1/n)·2(1−η)(1−cos θ) = (0.1/n)(1−η)|x+e₁|².

B part: ψ(q) = (√q−1)² is convex. The mean of |x−B|² is q₀ − 2h(1−cos θ), where q₀ = (1+h)²+b² is the value at −e₁, and ψ′(q₀) = 1−1/√q₀ ≤ η. By Jensen and the tangent line, the B part falls by at most βηh|x+e₁|², which is negligible. ∎

**Proof of (b).** Let x = (cos θ, sin θ·w).

B part: |x−B\_i^±|² = Q ∓ 2b sin θ·w\_i with Q = q₁ + 2h(1−cos θ), q₁ = e²+b². With χ(q) = (√q−e)² and (★),
avg(|x−B|−e)² ≥ χ(Q) + e b² sin²θ/(nQ^{3/2}) ≥ χ(q₁) + (η²/6)(1−cos θ) + (η/(2n)) sin²θ,
because χ is convex with χ′(q₁) = 1−e/√q₁ ≥ η/3, and Q → 1 as η → 0.

A part: let q be the mean of |x−A|², and ρ₁ = √((2−η)²+η²) < 2 the common distance from e₁. Convexity of ψ, with slope 1−1/ρ₁ ≤ 1/2 at ρ₁², gives avg(|x−A|−1)² ≥ (value at e₁) − (1−cos θ). Also the value at e₁ is below 1, so the difference is at least (1−√q)² − 1 ≥ −2√q, and q ≤ 2η² + 2(1+cos θ).

Let K = 4nδ²/β.
- If 1+cos θ ≥ Kη: sin²θ ≥ Kη(1−cos θ), so the B part gains at least βKη²(1−cos θ)/(2n) = 2δ²η²(1−cos θ), and the A part loses at most δ²η²(1−cos θ).
- If 1+cos θ < Kη: the B part gains at least βη²(1−cos θ)/6 ≥ βη²/6, and the A part loses at most 2δ²η²√(2η²+2Kη) = O(η^{5/2}).

Both cases give (b) for small η. ∎

**Proof of (c).** At −e₁ the A part contributes 2(√2η−δη)·η/(√2η) = −η/(4n), and the B part at most 1.5βη + O(η²). At e₁ the A part contributes O(η²), and the B part at most βη + O(η²). The sum is −η/(4n) + η/(8n) + O(η²) < 0. ∎

## 3. The light points settle more than 2 apart
Fix such an η, and let s → 0. Let x minimise (|x|−1)² + sV\_o(x), and write x = t·u with |u| = 1.
- Comparing with −e₁ gives |t−1| = O(√s). The frame does not meet the unit sphere, so V\_o is smooth near it.
- Comparing with −t·e₁ gives V\_o(tu) ≤ V\_o(−te₁). By (a) and smoothness, c|u+e₁|² ≤ C|t−1||u+e₁|, so |u+e₁| = O(√s).
- The radial derivative vanishes: 2(t−1) = −s∂\_rV\_o(x). So t−1 = O(s), then |u+e₁| = O(s), and t = 1 − (s/2)∂\_rV\_o(−e₁) + O(s²).

The same holds for o′ at e₁. The distance between the two is therefore at least
2 − (s/2)(∂\_rV\_o(−e₁) + ∂\_rV\_{o′}(e₁)) − O(s²), which exceeds 2 for small s, by (c). This holds for every choice of the two minimisers. It stays true if the masses change slightly, so we may take them rational, and then multiply them to be integers m\_p.

## 4. From the metric space to a graph
Let S = F ∪ {o,o′}. For an integer K put ρ\_K = ⌈Kρ⌉, a metric on S with integer values at most K. The map s ↦ (ρ\_K(s,t))\_{t∈S} embeds it isometrically in the king's graph on {0..K}^S (vertices adjacent when all coordinates differ by at most 1), whose distance is the sup distance and whose diameter is K. Replace each frame vertex p by a clique of N·m\_p twins with the same neighbours. The diameter is still K.

Take an optimal layout. By the 18D theorem it has diameter below 18K. C denotes constants independent of K and N.

*Frame.* Compare with the layout that puts an optimal layout of each clique (diameter at most 18) at K·p, and the other vertices anywhere in a ball of radius K. Each clique's own energy is already minimal there. Pairs from different frame cliques cost at most C/K² each, and all pairs with a non-frame vertex cost at most C\_K·N. So in the optimal layout the frame cliques' own energies exceed their minimum by at most CN²/K² + C\_K N, and the pairs between frame cliques cost at most the same amount. The minimal energy of a clique with m vertices is at most m²/2 (put all twins at one point), so each clique's own energy is at most CN². Hence, for N large after K:
- two random twins of one clique have mean squared distance at most C,
- for frame points p ≠ q and random twins, the mean of (|x−x′|/ρ\_K(p,q) − 1)² is at most C/K².

Divide the layout by K. As K → ∞ (N large after K), each clique concentrates at one point in mean square, and the mutual distances of these points tend to those of F. F spans ℝ^r, so after an isometry the points tend to F.

*Light points.* The position of o minimises its own energy with all else fixed. The at most (K+1)^{|S|} other non-frame vertices (o′ included, for o) contribute at most C\_K at any position within the layout's range, which is negligible against order N from the frame. That is why Section 3 has no o–o′ term. Divided by N, the energy of o converges, uniformly on bounded sets, to its cost in Section 3. So limits of the position of o minimise that cost, and the same holds for o′. By Section 3, for K large and then N large, o and o′ are more than 2K apart in every optimal layout. ∎

## 5. Checks
- `scripts/check_conditions.py` evaluates (a), (b), (c) numerically for r = 2, 3, 4, 7. They hold once η is small enough (10⁻⁴ for r = 2, 10⁻⁶ for r = 7).
- `scripts/plane_example.py` gives a concrete metric space in the plane. It checks every triangle inequality and minimises the two costs from 120 random starts. The light points settle 2.00032 apart.

The full proof is also checked in Lean for every r (`TwoD.two_diam_false_all` in `lean/TwoDiamFalseAll.lean`). Lean uses A = (−(1−η), ±¾η e\_i) and δ = (5/4)(1 + 1/(16n)), β = 1/(40n), η = 10⁻¹⁰n⁻⁴, which keeps all constants rational; the argument is the same.

The margin in the plane example is small (0.016%). The largest possible ratio is not known; the upper bound is 18.
