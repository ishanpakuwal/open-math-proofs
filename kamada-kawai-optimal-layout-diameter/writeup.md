# Optimal Kamada–Kawai layouts: the 2D conjecture fails in every dimension, and the diameter is below 18D

**AI-assisted proof (Claude)**

**Lean status:** complete. `lean/TwoDiamFalseAll.lean` proves both theorems in every dimension (`TwoD.two_diam_false_all`, `TwoD.conjecture_false_all`, and the 18D bound `LayoutDiameter.graph_layout_diameter`), with no `sorry` and standard axioms only. `lean/LayoutDiameter.lean` is the 18D bound on its own, for general dissimilarities.

## The problem

E. Demaine, A. Hesterberg, F. Koehler, J. Lynch and J. Urschel, *Multidimensional Scaling: Approximation and Complexity* (ICML 2021, arXiv 2109.11505), study the Kamada–Kawai objective for a connected graph G on n vertices,

  E(x) = Σ\_{i<j} (‖x\_i − x\_j‖/d(i,j) − 1)², x\_1, …, x\_n ∈ ℝ^r,

where d is the graph distance. Their Lemma 5 says that if G has diameter D, every optimal layout has diameter O(D log log D), explicitly at most 8D + 4D log₂log₂(2D) (Lemma 10 in Appendix A). They "conjecture that this is not tight, and that the diameter of an optimal layout of a diameter D graph is always at most 2D." Section 4.3 of Urschel's 2021 MIT thesis gives the same bound and the same conjecture.

## Results

**Theorem 1 (the conjecture is false in every dimension).** For every r ≥ 1 there is a connected graph G such that every minimizer of E in ℝ^r has two vertices more than 2·diam(G) apart. For r = 1 the graph below has width about 2.06·diam(G) in the limit, about 3% over 2D. For r ≥ 2 a different graph is used; its proof is in [higher-dimensions.md](higher-dimensions.md).

**Theorem 2 (the right order is D).** Let d(i,j) = d(j,i) be any positive numbers with d(i,j) ≤ D for i ≠ j. Then every minimizer x of E, in any dimension r, satisfies ‖x\_i − x\_j‖ < 18D for all i, j.

So the log log factor in Lemma 5 can be removed, and the conjectured constant 2 is wrong in every dimension. Theorem 2 beats the explicit bound of Lemma 5 for D ≥ 26. It does not use the triangle inequality, so it holds for all dissimilarity data.

**Still open:** the best constant in each dimension. It is more than 2 and at most 18. On the line, the graph proved below exceeds 2D by about 3% (2.06D); the widest example found numerically exceeds it by about 5% (2.105D, a weighted five-cluster metric, computed but not part of the proof). In the plane the numerical example exceeds 2D by about 0.016% (2.00032D); the proof for r ≥ 2 gives only "more than 2D". For the complete graph and r = 1 the optimal layout has diameter 2(1 − 1/n)D.

## Proof of Theorem 1 on the line

### The graph

Let 200 | D. Start with the king's graph on {0,…,D}²: two points are adjacent if both coordinates differ by at most 1. Distance is the maximum of the coordinate differences, so the diameter is D. Let L = 0.995D. Replace X = (0, L) by a clique A of N twins and Y = (L, 0) by a clique B of 10N twins (twins are adjacent and have the same neighbours). Other distances and the diameter do not change. Let o = (0.3D, D) and o' = (D, L). Then
d(A,B) = L, d(o,A) = 0.3D, d(o,B) = D, d(o',A) = D, d(o',B) = L.
Take D ≥ 10⁶, and then N so large that all other vertices number at most 10⁻¹¹ N/D².

### Proof

Divide all distances and positions by D. So L = 0.995, twins are at distance ε = 1/D ≤ 10⁻⁶, all distances lie in [ε, 1], and R, the set of vertices outside A ∪ B, has |R| ≤ 10⁻¹¹ε²N. Sums below run over ordered pairs. Let x be any minimizer, and let μ, ν be the means of x over A and B.

**1. The cliques are tight.** Putting everything at one point gives E(x) ≤ n² ≤ 144N². For twins at distance R, R² ≤ 2ε²((R/ε − 1)² + 1). Summing over A × A and over B × B gives Σ\_A (x\_a − μ)² ≤ 145ε²N and Σ\_B (x\_b − ν)² ≤ 25ε²N.

**2. The stick has the right length: | |μ − ν| − L | ≤ 10⁻⁴.** Compare with the layout that moves A rigidly to mean L, moves B rigidly to mean 0, and puts R at 0. The costs inside A and inside B do not change. The A–B cost of the new layout is at most Σ(u\_a − v\_b)²/L² ≤ 1600·10⁻¹² N², where u, v are the deviations from the means. Each vertex of R costs at most 3N/ε², together 3·10⁻¹¹N². So the A–B cost of x is at most 1700·10⁻¹²N². Since (|μ−ν| − L)² ≤ 2(|x\_a − x\_b|/L − 1)² + 2(u\_a − v\_b)² for each of the 10N² pairs, averaging gives (|μ−ν| − L)² ≤ 10⁻⁸.

**3. Light vertices.** Reflect so that μ ≥ ν. Let g ∈ R have distance α to A and β to B, with α, β ≥ 0.3. Moving only g to a point s cannot lower the energy. For a clique, Σ\_A(|s − x\_a|/α − 1)² equals N(|s − μ|/α − 1)² + Σ\_A(x\_a − μ)²/α² up to a one-sided error 2N·13ε/α. The variance term does not depend on s and cancels. The other vertices of R are within 20 of s, because every optimal layout has diameter below 18 (Theorem 2), so they cost at most 400|R|/ε² ≤ 10⁻⁸N. Hence for φ(s) = (|s − μ|/α − 1)² + 10(|s − ν|/β − 1)² we get
φ(x\_g) ≤ φ(s) + 0.01 for all s with |s − ν| ≤ 2.

**4. Two one-variable checks.** Write Δ = μ − ν ∈ [0.9949, 0.9951] and r = x\_g − ν.
- For o (α = 0.3, β = 1), take s = ν + 1.155. Then φ(s) + 0.01 ≤ 0.4685, but φ ≥ 0.4711 whenever r ≤ 1.13. So x\_o > ν + 1.13.
- For o' (α = 1, β = 0.995), take s = ν − 0.906. Then φ(s) + 0.01 ≤ 0.9032, but φ ≥ 0.9058 whenever r ≥ −0.87. So x\_{o'} < ν − 0.87.

So x\_o − x\_{o'} > 2, that is, more than 2D before scaling. ∎

In the limit of large D and N the two points sit at about 1.155D and −0.906D from Y, a total of about 2.06D.

## Proof of Theorem 2

Scale so that D = 1. Fix a unit vector u and a median m of the numbers ⟨u, x\_i⟩, and let t\_i = ⟨u, x\_i⟩ − m. So at least n/2 points have t\_i ≤ 0. Let N(s) be the number of i with t\_i ≥ s. We show t\_i < 9 for all i. Applying this to u and −u, with u the direction of x\_i − x\_j, gives the theorem.

**Start: N(6) ≤ n/25.** Putting all points at one place costs n(n−1)/2, so E(x) ≤ n²/2. A pair with t\_i ≤ 0 and t\_j ≥ 6 costs at least (6−1)² = 25, and there are at least (n/2)N(6) such pairs.

**Compression.** Let s > 1 and 0 ≤ h. Move every point down in direction u by δ(t\_i), where δ(t) = min(h, max(0, t − s)). Points below s stay, points between s and s+h drop to s, and points above s+h drop by h. Take a pair with t\_i ≤ t\_j, put y = t\_j − t\_i, and let R and R' be its distance before and after. Then R' ≤ R, R − R' ≤ h and R' ≥ y − h.

- *Cost increase.* The cost of a pair can only increase if R' < d(i,j) ≤ 1, so only if y < 1 + h and t\_j > s. The increase is at most 1, and it is at most 4h/y. (If y > 4h, the increase is at most 2h/d(i,j), and d(i,j) > y − h ≥ 3y/4.)
- *Gain.* If t\_i ≤ 0 and t\_j ≥ s + h, then R² − R'² = h(2y − h), and the cost drops by at least 2h(s−1).

Since x is optimal, the total gain is at most the total increase. Suppose that for each j with t\_j ≥ s the increases over the lower points i add up to at most G. Then

  (n/2) · N(s+h) · 2h(s−1) ≤ N(s) · G.  (1)

**Iteration.** Let h\_k = (3/4)^k/4 and s\_k = 9 − (3/4)^k, so s\_0 = 8 and s\_{k+1} = s\_k + h\_k. We show by induction that

  N(s\_k) ≤ (n/25) 2^{−k}.  (2)

For k = 0 this is the start. To pass from k to k+1 use (1) with s = s\_k and h = h\_k. Since s\_k − 1 ≥ 7, it is enough that G ≤ (7/2) n h\_k. For k = 0, only points with t\_i ≥ 6 matter, so G ≤ N(6) ≤ n/25. For k ≥ 1, sort the lower points i by height:

- t\_i ≥ s\_{k−1}: each contributes at most 1, in total at most (n/25)2^{−(k−1)} ≤ (n/25)(16/3)h\_k.
- s\_m ≤ t\_i < s\_{m+1} with m ≤ k−2: here y ≥ h\_{m+1}, so the total is at most (n/25)2^{−m}·4h\_k/h\_{m+1}. Summed over m this is at most (n/25)·64h\_k.
- 6 ≤ t\_i < 8: here y ≥ h\_0, so the total is at most (n/25)·16h\_k.
- t\_i < 6: here y ≥ 2 > 1 + h\_k, so nothing.

Altogether G ≤ (85.34/25) n h\_k < (7/2) n h\_k. This proves (2).

For large k the right side of (2) is below 1, so N(s\_k) = 0. Since s\_k < 9, no point has t\_i ≥ 9. ∎

The gain over the paper's argument comes from the shrinking steps. The paper lowers strips of fixed width D. Here the strip width shrinks geometrically, more slowly than the number of points above it, so the total distance covered stays bounded.

## What is checked

**Lean** (Lean 4.36.0 with Mathlib v4.36.0, no `sorry`, axioms only `propext`, `Classical.choice` and `Quot.sound`):
- `lean/TwoDiamFalseAll.lean` (4,385 lines, about 2 minutes):
  - `TwoD.two_diam_false_all`: for every r ≥ 1 there is a connected graph that has an optimal layout in ℝ^r, and every optimal layout in ℝ^r has two vertices more than 2·diam(G) apart.
  - `TwoD.conjecture_false_all`: for each fixed r ≥ 1, the conjecture is false.
  - `TwoD.exists_optimal`: every finite connected graph has an optimal layout in ℝ^r, so the statements are not vacuous.
  - `LayoutDiameter.graph_layout_diameter`: Theorem 2 for graphs, with the paper's objective (a sum over i < j) and graph distance. It is used in the proofs of Theorem 1.
  - For r ≥ 2 the Lean proof follows [higher-dimensions.md](higher-dimensions.md) with slightly different constants, chosen to be rational.
- `lean/LayoutDiameter.lean`: `diameter_lt` is Theorem 2 for general dissimilarities in any real inner product space.

**Scripts** (numerical illustrations, not part of the proof): `scripts/particles_44.py` finds a 44-point example with general distances and width 2.03975D; `scripts/weighted_exact.py` enumerates every order of a weighted five-cluster example (width 2.105D); `scripts/stick_thresholds.py` explores the parameter choices behind step 4; `scripts/check_conditions.py` evaluates conditions (a), (b), (c) of the higher-dimensional proof for r = 2, 3, 4, 7; `scripts/plane_example.py` gives a concrete metric space in the plane whose two light points settle 2.00032 apart.

## Earlier work

No earlier counterexample to the 2D conjecture, in any dimension, and no earlier improvement of Lemma 5 was found. The search covered GitHub issues, code and READMEs; indexes of AI-written preprints and results; DataCite (Zenodo); arXiv searches for "Kamada-Kawai", optimal layouts, stress and multidimensional scaling; the authors' later arXiv papers; and the 25 papers that OpenAlex lists as citing the ICML paper, of which the nine on arXiv were text-searched (2509.09652, 2609.06329, 2612.07493, 2410.19066, 2402.06706, 2311.17840, 2312.02435, 2306.06727, 2502.16152). None of them returns to the 2D conjecture or to Lemma 5. A further arXiv search for the plane and higher dimensions, with eleven recent papers on Kamada–Kawai and stress layouts text-searched, found nothing either.
