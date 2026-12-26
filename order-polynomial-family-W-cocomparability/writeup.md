# The family W of Dong's chromatic-polynomial paper is the class of cocomparability graphs

**AI-assisted proof (Claude)**

**Source.** Fengming Dong, *New expressions for order polynomials and chromatic polynomials*, J. Graph Theory 94(1) (2020) 30–58, arXiv:1909.02310, Section 5: Problem 5.1 ("Characterize the family W") and Conjecture 5.1 (trees in W).

**Setting.** For a graph G on vertex set [n], W(G) is the set of triples a < b < c such that ac is the *only* edge among a, b, c. The paper's main theorem says that W(G) = ∅ exactly when `(−1)^n χ(G, −x)` equals a certain sum of order polynomials. The family **W** consists of the graphs G that have some labelling ω with W(G_ω) = ∅.

**Conjecture 5.1.** A tree T on n vertices is in W if and only if n ≤ 2, or the tree T′ obtained by deleting all leaves of T is a path. (Equivalently, T is a caterpillar.)

## Result

**Theorem 1 (answers Problem 5.1).** W is exactly the class of cocomparability graphs, the graphs whose complement has a transitive orientation.

*Proof.* A labelling with W(G_ω) = ∅ is precisely an ordering of V(G) in which, for every a < b < c with ac ∈ E, at least one of ab, bc is in E. This is the "umbrella-free" (or cocomparability) ordering. It is a standard fact that a graph has such an ordering if and only if it is a cocomparability graph (Kratsch and Stewart, *Domination on cocomparability graphs*, SIAM J. Discrete Math. 6 (1993); see also Damaschke 1992).

For completeness, here is the short argument. If the complement Ḡ has a transitive orientation, take a linear extension < of that partial order. Suppose a < b < c with ac ∈ E but ab, bc ∉ E. Then ab and bc are edges of Ḡ, oriented a→b→c by the linear extension. Transitivity then forces a→c in Ḡ, contradicting ac ∈ E.

Conversely, given an umbrella-free ordering, orient each edge xy of Ḡ from the smaller label to the larger. If x < y < z with xy, yz ∈ E(Ḡ), then xz ∉ E, since otherwise {x, y, z} would be a forbidden triple. So xz ∈ E(Ḡ), oriented x→z, and the orientation is transitive. ∎

**Theorem 2 (proves Conjecture 5.1).** A tree is in W if and only if it is a caterpillar.

*Proof.* The "if" direction is proved in the paper; it also follows from caterpillars being interval graphs, hence cocomparability graphs.

"Only if": suppose T′ is not a path. Since T′ is a tree, it has a vertex v of degree at least 3 in T′. Pick three neighbours u_1, u_2, u_3 of v in T′. Each u_i is not a leaf of T, so it has a neighbour w_i ≠ v. In a tree, the vertices v, u_i, w_i (i = 1, 2, 3) induce the spider S(2,2,2), the claw with each edge subdivided once.

Membership in W is inherited by induced subgraphs: restrict the labelling and keep its order. The forbidden triples of the subgraph are forbidden triples of G. So it suffices that S(2,2,2) ∉ W. This holds because w_1, w_2, w_3 form an asteroidal triple, and cocomparability graphs are AT-free (Golumbic, Monma and Trotter, 1984). A direct check of all 5040 labellings of S(2,2,2) confirms it (`check.py`). ∎

Consequently, the paper's polynomial identity holds for G under some labelling exactly when G is a cocomparability graph. For trees, this happens exactly when the tree is a caterpillar.

## Checks

`check.py` (output in `check_output.txt`):

* none of the 5040 labellings of S(2,2,2) avoids the forbidden triples;
* for all 95 trees with up to 9 vertices, membership in W (by brute force over labellings) agrees with being a caterpillar.

## Prior work

The proof is short, and every ingredient is classical: the umbrella-free characterisation of cocomparability graphs, and the AT-freeness of cocomparability graphs. The contribution is noticing that Dong's family W is this classical class. We found no statement of this connection in the paper, its journal abstract, or the works we checked: GitHub code search, the graph-theory-AI registry entry for the paper (which only collects it), and web search (2026-12-26). The result is modest.

## Lean check

`FamilyW.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound).

* **Checked:** Theorem 1 (`inW_iff_cocomparability`) and Conjecture 5.1 in the wording of the paper (`dong_conjecture`): a finite tree is in W if and only if it has at most 2 vertices or deleting its leaves gives a path. Both directions are proved from scratch. The spider step is a short argument for all labellings at once (each foot of the spider lies on the same side of the centre and of the other two feet), so it does not use the 5040 labellings, the asteroidal-triple theorem or interval graphs.
* **Assumed:** nothing.
* **By hand:** the link from W to the polynomial identity, which is Dong's main theorem, and the search for earlier work.
