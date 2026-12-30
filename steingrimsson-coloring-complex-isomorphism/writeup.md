# The coloring complex determines the graph (five or more vertices)

**AI-assisted proof (Claude)**

## The question

E. Steingrímsson, "The coloring ideal and coloring complex of a graph", J. Algebraic Combin. 14 (2001) 73–84 (arXiv math/0104063), Section 3, after Theorem 14:

> "it is possible for two non-isomorphic graphs to have isomorphic coloring complexes. Namely, there are two non-isomorphic graphs on n ≥ 4 vertices and two edges. It follows from Theorem 14 that the coloring complexes of these graphs must be isomorphic, because each consists of two edge-spheres that intersect in a way independent of whether the edges in question are disjoint. Although these are the only examples we know of non-isomorphic graphs with isomorphic coloring complexes we do not know what the situation is in general."

## Answer

**Theorem.** Let G and H be graphs on [d] with Δ\_G ≅ Δ\_H.
- If d ≥ 5, then G ≅ H.
- If d = 4, then G ≅ H, unless {G, H} is the pair "path with two edges" and "two disjoint edges" (padded with isolated vertices). That pair has isomorphic complexes.
- If d ≤ 3, then G ≅ H.

So the paper's example is an example only for n = 4, and it is the only one.

## Definitions (the paper's)

G is a graph on [d] with e edges. The cone points ∅ and [d] are removed, as in the paper (Section 3). Then Δ\_G is the subcomplex of the order complex of the proper nonempty subsets of [d] whose faces are the chains ∅ = S\_0 ⊂ S\_1 ⊂ … ⊂ S\_k ⊂ S\_{k+1} = [d] in which some block S\_i ∖ S\_{i−1} contains an edge. By Theorem 14 of the paper, the facets are the chains with exactly one two-element step, and that step is an edge: (d−1)! facets per edge. The *facet degree* of a face is the number of facets that contain it. The 1-skeleton is the graph on the vertices of Δ\_G, with S and T adjacent when {S, T} is a face.

We write e(X) for the number of edges inside X ⊆ [d], and rk(G) for the number of vertices minus the number of components. An isomorphism preserves facet degrees of vertices and of pairs of vertices, 1-skeleton degrees, the number of facets (so e = #facets/(d−1)!), and the h-vector. The h-vector determines the chromatic polynomial P(G; t) (paper, Theorem 13).

## Proof

**Facet degrees.** If S is a vertex with |S| = s, then

  deg(S) = e(S)·(s−1)!(d−s)! + e(S^c)·s!(d−s−1)!.

(A facet that uses edge ij passes through S exactly when S does not separate i from j. Merge i and j into one letter. If ij ⊆ S, then S is the set of the first s−1 letters; if ij ⊆ S^c, the first s letters.) For v ≠ w, the facets through both {v} and [d]∖{w} have blocks {v}, [d]∖{v,w}, {w}, so their number is

  c(v, w) = e(G−v−w)·(d−3)!.

Put c(v, v) = 0. This is the facet degree of the pair ({v}, [d]∖{v}), which is not a face.

**Step 1: recognising singletons and co-singletons.** Let N(S) be the 1-skeleton degree. Since {S, T} is a face only if S ⊂ T or T ⊂ S:
- If 2 ≤ s ≤ d−2, then N(S) ≤ (2^s − 2) + (2^{d−s} − 2) ≤ 2^{d−2}.
- For S = {v}, the neighbours are the T ⊋ {v} with T ≠ [d]. Such a T fails exactly when T∖v and T^c are both independent, that is, when they form a 2-colouring of G−v with both classes nonempty. If G−v has an edge, every proper 2-colouring has both classes nonempty, so N({v}) = 2^{d−1} − 2 − P(G−v; 2). The same holds for [d]∖{v}, by complementation, which is an automorphism of the order complex preserving Δ\_G.
- If rk(G−v) ≥ 2, then P(G−v; 2) ≤ 2^{(d−1)−2}, so N ≥ 3·2^{d−3} − 2 > 2^{d−2} when d ≥ 5. If rk(G−v) = 1 (one edge), then N = 2^{d−2} − 2.

Call G *good* if rk(G−v) ≥ 2 for every vertex v. Then G is good exactly when Δ\_G has 2d vertices with N > 2^{d−2}, and otherwise it has fewer. So H is good when G is, and an isomorphism φ maps the set X of singletons and co-singletons of Δ\_G onto that of Δ\_H.

**Step 2: a matrix.** Let G be good.
- deg({v}) = deg([d]∖{v}) = e(G−v)·(d−2)!, so the facet degree of a singleton or co-singleton gives deg\_G(v) = e − e(G−v).
- Two singletons are not comparable, so they are not adjacent; the same holds for two co-singletons. {v} is adjacent to [d]∖{w} exactly when v ≠ w and e(G−v−w) > 0.
- That bipartite graph on X has minimum degree at least d−2. Indeed {v} misses [d]∖{w} with w ≠ v only if every edge of G−v meets w. Then G−v is a star centred at w, and w is unique because G−v has at least two edges. Since d−2 > d/2, any two vertices on one side have a common neighbour, so the graph is connected and its two sides are determined. Hence φ maps singletons to singletons and co-singletons to co-singletons, or swaps the two classes.

Define A\_G(v, w) = c(v,w)/(d−3)! − e + deg v + deg w. Then A\_G(v, w) is the adjacency a\_vw for v ≠ w, and A\_G(v, v) = 2deg v − e. c(v,w)/(d−3)! is symmetric in v and w, so A\_G is symmetric. In either case of Step 2 there are bijections α, β of [d] with deg\_H(αv) = deg\_G(v) = deg\_H(βv) and A\_G(v, w) = A\_H(αv, βw) for all v, w. (If the classes are preserved, φ{v} = {αv} and φ([d]∖w) = [d]∖βw. If they are swapped, use the symmetry of A\_H.)

**Step 3: from α, β to an isomorphism.** If 2deg v − e ∉ {0, 1}, then A\_H(αv, βv) is not an adjacency value, so αv = βv. Call v *dangerous* otherwise. A dangerous vertex has degree δ = ⌈e/2⌉. Since α and β preserve degrees and agree off the dangerous set, both map the dangerous set of G onto that of H.
- 0 or 1 dangerous vertices: α = β, and a\_G(v,w) = a\_H(αv, αw), so G ≅ H.
- 2 dangerous vertices u, w with α ≠ β: put x = αu = βw and y = αw = βu. For every other z, with z' = αz = βz, we get a\_G(u,z) = a\_H(x,z') = a\_H(y,z') = a\_G(w,z) (from A\_G(u,z), A\_G(z,u), A\_G(w,z), A\_G(z,w)). Since deg\_G u = deg\_H x = δ, also a\_G(u,w) = a\_H(x,y). So α is an isomorphism.
- 3 or more dangerous vertices: three vertices of degree δ force e ≥ 3δ − 3, so e ≤ 6 (e even) or e ≤ 3 (e odd). check\_step3.py lists every good graph with at most 6 edges and at least 3 dangerous vertices: K3 ∪ K2, C4, P5 (4 edges), and K4, the net, and the triangle 012 with edges 03, 13, 24 (6 edges), each with isolated vertices added. The degree sequence (known from Step 2) and the chromatic polynomial separate all six. (P5 and K3 ∪ K2 share a degree sequence, but P(K3 ∪ K2) has the factor t−2 and P(P5) does not.) So G ≅ H.

**Step 4: graphs that are not good.** Then some G−v has at most one edge, so G is either a star K\_{1,k} with k = e edges, or a star K\_{1,k−1} plus one edge f not through its centre, plus isolated vertices in both cases. For d ≥ 5 the complex determines Σ\_v deg\_G(v)² (Lemma below). The values are:
- k² + k for the star;
- (k−1)² + (k−1) + 2, 4 or 6 when f meets 0, 1 or 2 leaves.

For a fixed k the four values differ, except that the star equals the "c = 2k" case. For k = 1 and k = 2 the two graphs are the same (one edge; the path P3). For k = 3 they are K\_{1,3} and K3, whose chromatic polynomials t(t−1)³t^{d−4} and t(t−1)(t−2)t^{d−3} differ. A non-good graph is determined by k, by which of the four types it is, and by d, so G ≅ H. ∎

**Lemma (d ≥ 5): Δ\_G determines Σ\_v deg\_G(v)².** Write w\_e(S) for the contribution of edge e to deg(S). Then Σ\_S deg(S)² = Σ\_{e,f} Σ\_S w\_e(S) w\_f(S). The diagonal terms are the same for every edge. An ordered pair e ≠ f contributes C\_sh if the two edges share a vertex and C\_dj if they are disjoint, and both depend only on d. Put a(s) = (s−1)!(d−s)!, so that s!(d−s−1)! = a(s+1). Pairing s with d−s and using C(d−3, s−3) = C(d−4, s−4) + C(d−4, s−3), we get C\_sh − C\_dj = 2 Σ\_s C(d−4, s−3)·a(s)·(a(s) − a(s−1)). With m = d−4 and t = s−3 this equals 2·m!·Σ\_{t=0}^{m} (2t−m)·g(t), where g(t) = (t+1)(t+2)(t+1)!·(m+1−t)(m+1−t)!. Now g(t)/g(m−t) = (t+2)/(m−t+2), so pairing t with m−t shows the sum is positive for m ≥ 1 and zero for m = 0. Hence for d ≥ 5 the number of ordered pairs of adjacent edges, Σ\_v deg(v)(deg(v)−1), is determined, and so is Σ\_v deg(v)². ∎

**Small d.** For d = 4, check.py runs a full isomorphism test (VF2 on vertex–facet incidence graphs) on all 10 graphs with an edge. The only coincidence is the two-edge pair. For d ≤ 3, graphs with the same number of edges are isomorphic, and Δ\_G determines e.

Why the paper's argument fails for d ≥ 5: it shows only that the pairwise intersection of two edge-spheres looks the same in both cases. The facet degrees differ. At d = 5 the vertices of Δ for the path have facet degrees 4⁸ 6⁸ 8² 12⁴, and for two disjoint edges 4⁸ 6⁸ 10⁴ 12².

## Computer checks

- check.py (about 4 s; networkx): the degree formula against facet enumeration; the d = 4 classification; an independent invariant that separates all graphs on 5, 6 and 7 vertices (33, 155 and 1,043 graphs with an edge); and the Lemma's identity and sign for 4 ≤ d < 40.
- check\_steps12.py: for every graph on 5, 6 and 7 vertices, the Step 1 bounds and the formula for N({v}); that "good" holds exactly when 2d vertices have N > 2^{d−2}; and the Step 2 minimum degree d−2.
- check\_step3.py: all 113 graphs without isolated vertices with 2 to 6 edges (counts 2, 5, 11, 26, 68, agreeing with the known numbers), and the list in Step 3.

## Lean

The whole result is checked in Lean 4 with Mathlib: `lean/ColoringComplex.lean` (2,916 lines). It compiles cleanly against Mathlib in about a minute and uses only the standard axioms (propext, Classical.choice, Quot.sound). No sorry, no native\_decide.

- Definitions follow the paper. `IsFace G C`: C is a chain of nonempty proper subsets of Fin d and some edge ij is separated by no member of C (the same as "some block contains an edge"). Vertices are the one-element faces. `ComplexIso G H`: a bijection of the vertex sets that maps faces to faces in both directions. Facets are not used as a definition.
- `ColCx.steingrimsson`: for d ≥ 5 and simple graphs G, H on Fin d, ComplexIso G H holds if and only if G and H are isomorphic. The edgeless graph is included (its complex is empty, and so is the other one).
- `ColCx.d4_exception`: for d = 4, the path with two edges and two disjoint edges have isomorphic complexes, yet the graphs are not isomorphic. The bijection is explicit; the face checks are done by `decide +kernel`.
- The route differs from the written proof in two places. Chromatic polynomials are not used: the number of edges comes from a facet count. The graphs with two or more "bad" vertices (at most three edges) are handled by a short classification (one edge; path or two disjoint edges; triangle or path with three edges), told apart by the number of edges and of bad vertices.

## Earlier work and caveats

- We have not read the journal version of Steingrímsson's paper. The arXiv text is v1.
- OpenAlex lists 42 citing works (W1719679702), which we checked by title. Hultman, "Coloring complexes and arrangements" (arXiv 0706.3657), read: it treats the coloring complex as a restricted arrangement and says nothing on graph isomorphism. Jonsson, "The topology of the coloring complex" (JACo 21, 2005): only the abstract was read (constructibility, polar complexes). A web search for isomorphic coloring complexes found nothing else. Example 6.9 of Aslam, Erickson and Sazdanovic (arXiv 2612.04527) is related but addresses the opposite direction; it does not answer this question.
- Searches of indexes of AI-written preprints and results, GitHub issues, READMEs and code, DataCite and OpenAlex found no claim.
