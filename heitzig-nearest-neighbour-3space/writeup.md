# Every metric space with at most 13 points has a nearest-neighbour picture in 3-space

**AI-assisted proof (Claude)**

**In short.** Heitzig asked whether every metric space with at most 13 points can be drawn in ordinary 3-space so that every point keeps its nearest neighbour. The answer is yes. The proof reduces the question to a finite one about the 1,301 trees with 13 vertices, and each tree is settled by an explicit placement with exact rational coordinates. The number 13 cannot be raised: one 14-point space has no such picture, by the solution of the thirteen spheres (Tammes) problem. An easy averaging argument also settles a second conjecture of the same paper (Conjecture 12, on drawing metric spaces on a line). Both theorems (apart from the sharpness example, which uses the Tammes result) are fully checked in Lean.

## The question

J. Heitzig, *Qualitative visualization of distance information*, arXiv [math/0201298](https://arxiv.org/abs/math/0201298) (2002), Section 6. Throughout the paper a finite metric space X has pairwise distinct distances, so every x has a unique nearest neighbour nn(x). A \*nearest neighbour representation\* of X in E³ is an injective map f: X → R³ with nn(f(x)) = f(nn(x)) for every x (nearest neighbours taken inside f(X)). The paper does not say "injective" explicitly, but its Proposition 6 and its remark on 15-point spaces need it. Without it the question would be trivial: send each component of the nearest-neighbour graph to two points according to its 2-colouring, with the components far apart, and every finite space would have a representation, even on a line. After showing that some 15-point spaces have none, Heitzig writes:

> However, one may hope that at least all linear orders on B(13) have a representation since there exist twelve such points on the sphere.
> **Conjecture 7.** Every metric space of up to thirteen elements has a nearest neighbour representation in E³.

He adds that the question of whether thirteen points on a unit sphere can have all pairwise distances larger than one was "still unproved".

## Answer

**Theorem 1.** (a) Every metric space with at most 13 points and distinct distances has a nearest neighbour representation in E³. The map f can be taken with rational coordinates.
(b) Some metric space with 14 points and distinct distances has none.

## Proof of (a)

**Step 1 (the nearest-neighbour graph).** Join each x to nn(x). Along a walk x, nn(x), nn(nn(x)), … the distances d(y, nn(y)) never increase, and they stay equal only when the walk turns back. So the only cycles are 2-cycles {r, q} with nn(r) = q and nn(q) = r. Each component of the graph is therefore a tree with one \*root edge\* rq, and every other vertex v has a *parent* nn(v), one step closer to the root edge. This is Heitzig's Proposition 5 (bi-rooted forests). Each component has at least 2 and at most 13 vertices.

**Step 2 (strict unit placements).** Call a placement φ of a tree T in R³ *strict* if adjacent vertices are at distance exactly 1 and non-adjacent vertices at distance greater than 1.

*Every tree with at most 13 vertices has a strict placement.* A tree with fewer than 13 vertices becomes a 13-vertex tree when a path is attached at one vertex. The original tree is an induced subtree of the new one, so restricting a strict placement of the larger tree gives one of the smaller. It is enough to treat the 1,301 trees with 13 vertices (OEIS A000055). For each of them the file [`scripts/tree_embeddings_13.json`](scripts/tree_embeddings_13.json) lists 13 points with rational coordinates. Every edge vector is a rational unit vector, from inverse stereographic projection of a rational point. [`scripts/check.py`](scripts/check.py) checks with exact fractions that edges have squared length 1 and non-edges squared length greater than 1. The placements were found by numerical optimisation with a margin and then rounded to rational unit vectors. The proof needs only the final exact check.

**Step 3 (lengthening the edges outward).** Take one component T with root edge rq and a strict placement φ. Let δ > 0 be the smallest amount by which a non-adjacent distance exceeds 1. List the vertices other than r and q as v₁, v₂, … in breadth-first order from the root edge, let h(v) be the number of edges from v to the root edge, and for a small ε > 0 put

ψ(r) = φ(r), ψ(q) = φ(q), ψ(vᵢ) = ψ(p) + λᵢ (φ(vᵢ) − φ(p)), where p is the parent and λᵢ = 1 + ε (h(vᵢ) + i/100).

Then the root edge has length 1, the edge from v to its parent has length λ(v), and λ increases strictly from parent to child. Each point moves by O(ε), so for ε small enough every λ is below 1 + δ/2 and every non-adjacent distance stays above 1 + δ/2. Then:
- for v other than r and q, its parent is at distance λ(v), its children are at distances λ(c) > λ(v), and everything else is farther than 1 + δ/2. So the nearest neighbour of ψ(v) is ψ(nn(v));
- r has q at distance 1, its children at distances greater than 1 and everything else farther, so its nearest neighbour is q, and the same holds for q.

**Step 4 (components).** Translate the components far apart, for example so that points of different components are more than 3 apart. Since every nearest-neighbour distance is below 2, nothing changes. The resulting f is injective and nn(f(x)) = f(nn(x)) for all x. ∎

[`scripts/check.py`](scripts/check.py) also runs this construction end to end, with exact arithmetic, on 300 random metric spaces with 2 to 13 points.

## Proof of (b)

Let X = {r, q, c₁, …, c₁₂} with d(r, q) = 1, d(r, cᵢ) = 2 + i/1000, d(q, cᵢ) = 5/2 + i/1000 and d(cᵢ, cⱼ) = 7/2 + (12i + j)/10⁵ for i < j. All distances apart from d(r, q) lie in [2, 3.6], and the triangles through rq are checked directly, so this is a metric with distinct distances (verified in [`scripts/check.py`](scripts/check.py)). Here nn(r) = q, nn(q) = r and nn(cᵢ) = r.

Suppose f represents X, and write the points by their names. Since f is injective, the 14 image points are distinct, so the nearest-neighbour conditions below compare genuinely different points (cᵢ ≠ cⱼ for i ≠ j, and cᵢ ≠ q). For each i, nn(r) = q gives |rq| < |rcᵢ| and nn(cᵢ) = r gives |rcᵢ| < |qcᵢ|. So qcᵢ is the longest side of triangle rqcᵢ, and the angle at r is greater than 60°. Likewise, for i ≠ j, cᵢcⱼ is the longest side of triangle rcᵢcⱼ, so that angle at r is also greater than 60°. The 13 directions from r to q, c₁, …, c₁₂ then have pairwise angles greater than 60°. This is the argument from Heitzig's Proposition 6 and its 3-dimensional analogue. But 13 points on a sphere always have two at angular distance at most about 57.14°: this is the solution of the strong thirteen spheres (Tammes) problem by O. R. Musin and A. S. Tarasov, *Discrete Comput. Geom.* 48 (2012) 128–141. That is exactly the statement Heitzig called "still unproved". ∎

So 13 is the exact threshold: all spaces with at most 13 points have representations in E³, and some 14-point space does not. Heitzig's Table 1 recorded "1?" at 13 points and "< 1" only from 15 points on.

## Conjecture 12 of the same paper (easy)

**Theorem 2.** Every finite metric space with distinct distances can be mapped into the line E¹ with order accuracy at least 1/2.

This is Heitzig's Conjecture 12. He proved 3/7 − O(1/n) (Theorem 11). Here a pair of pairs counts as correct only when the strict orders agree, so ties in the image count as wrong.

*Proof.* A short averaging argument suffices. Map the points to independent uniform random points of [0, 1]. Ties occur with probability 0. For two distinct pairs, some permutation of X swaps them: swap x↔z and y↔w for disjoint pairs {x, y}, {z, w}, and swap y↔z for pairs {x, y}, {x, z} that share x. The joint law is invariant under permutations, so the image orders the two pairs either way with probability 1/2 each. The expected order accuracy is therefore exactly 1/2, and some map reaches at least 1/2. ∎

## Lean formalization

Both theorems are proved in Lean 4 with Mathlib ([lean/](lean/), a Lake project). The checked axioms are only `propext`, `Classical.choice` and `Quot.sound`. Nothing uses `native_decide` and nothing is assumed.

- `Heitzig.conjecture_7` (Theorem 1(a)). For a finite metric space X with at most 13 points and pairwise distinct distances, there is an injective f: X → E³ (`EuclideanSpace ℝ (Fin 3)`) such that whenever y is the nearest neighbour of x in X, f(y) is the nearest neighbour of f(x) among the points f(X). The definitions follow the paper: `IsNearest`, `DistinctDistances`, `IsNNRepresentation`.
- `Heitzig.conjecture_12` (Theorem 2). Order accuracy is counted over ordered pairs of distinct 2-element subsets. The maps used have no ties in the image, so for them this gives the same proportion as the paper's count over unordered pairs. The proof averages over the n! maps x ↦ 2^σ(x). Distances |2^a − 2^b| determine {a, b}, so there are no ties, and a permutation that swaps two given 2-subsets pairs each correct ordering with an incorrect one. This version needs no assumption on distinct distances.

How the 13-point bound is checked without enumerating trees by hand:
1. `HZData.lean` holds a catalogue of all 2,288 trees with 1 to 13 vertices, as parent arrays with integer points at scale 10⁴. It also holds 11,006 certificates: for each catalogue tree with at most 12 vertices and each vertex v, a permutation (with its inverse) showing that adding a leaf at v gives a catalogue tree.
2. `HZCheck.lean` checks with `decide +kernel` that edges have squared length in [9997², 10003²], non-edges at least 10300², and that every certificate maps edges to edges in both directions.
3. `HZForest.lean` proves by induction on vertices (adding a leaf or a new root) that every forest with at most 13 vertices is a disjoint union of catalogue trees, and so has an integer placement. Different components are moved 10⁶ apart.
4. `HZGeom.lean` stretches the edges outward to exact lengths 1 + 10⁻⁵·(rank), and proves that each point's parent becomes its strict nearest neighbour. This is Step 3, with an explicit error budget.
5. `HZMain.lean` builds the nearest-neighbour forest of X. Points are ranked by their distance to their nearest neighbour, which puts every point after its parent; this replaces the depth used in the text. The file then assembles the theorem.

Part (b) is not formalized: it rests on the Musin–Tarasov theorem. The scripts that produced the tables are in [lean/generator/](lean/generator/).

## Earlier work and what was checked

Searched on 30 December 2026: GitHub issues, READMEs and code for the arXiv id, the author and the topic words; indexes of AI-written preprints; OpenAlex (the paper has no recorded citers); and web searches. No earlier claim was found.

Related work:
- **Minimum spanning trees in 3-space.** J. King, *Realization of degree 10 minimum spanning trees in 3-space* (CCCG 2006), shows that every tree of maximum degree at most 10 can be drawn in 3-space as the minimum spanning tree of its vertices. The paper cites Liotta and Di Battista for degree at most 9 and for the bound that no tree of maximum degree greater than 12 can be realized. A strict unit placement as in Step 2 makes the tree the unique minimum spanning tree: its edges have length 1 and every other pair is longer. So Step 2 also shows that every tree with at most 13 vertices is a minimum spanning tree in 3-space, including those of maximum degree 11 and 12. This does not conflict with King's Conjecture 1, that some trees of maximum degree 11 cannot be realized, because our trees are small.
- **The planar problem.** P. Eades and S. Whitesides, *Nearest neighbour graph realizability is NP-hard* (LATIN 1995), treats the realizability of nearest-neighbour graphs in the plane (not read).
- **Conjecture 12.** This is the standard averaging argument; 1/2 is the usual random baseline for ordering problems. For context see Guruswami, Håstad, Manokaran, Raghavendra and Charikar, *Beating the random ordering is hard* (FOCS 2008), and Arvanitakis, Chatziafratis and Luo, arXiv 2605.03346, which shows that triplet accuracy of low-dimensional embeddings can collapse to the trivial 50%. No source was found that states the bound for metric spaces.
- **Not read:** Eppstein–Paterson–Yao (DCG 1997, cited by Heitzig), King's full preprint, and the ordinal-embedding papers (Alon et al.; Bilu–Linial).

## Files

- [`scripts/check.py`](scripts/check.py): exact checks (Part 1: the 1,301 placements; Part 2: the construction on random metric spaces; Part 3: the 14-point space). Needs `networkx`.
- [`scripts/tree_embeddings_13.json`](scripts/tree_embeddings_13.json): for each tree with 13 vertices, its graph6 string and 13 rational points (vertex order as in the graph6 string).
- [`lean/`](lean/): the Lean project (Lean 4.36, Mathlib), with the table generator in `lean/generator/`. Build with `lake build` inside `lean/`.
