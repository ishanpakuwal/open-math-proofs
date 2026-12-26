# A 17-vertex distance-critical graph whose complement is not Hamiltonian

AI-assisted proof (Claude)

## The question

A connected graph G is *distance-critical* if deleting any vertex v changes the distance between some pair of remaining vertices.

G. A. Tauscheck, *Generalizations of the Graham–Pollak Tree Theorem*, PhD thesis, University of South Carolina (2024), Question 6.5 (open-problem catalogue Q18):

> What is the smallest distance-critical graph whose complement is not Hamiltonian?

The thesis shows that every distance-critical graph on at most 11 vertices has a Hamiltonian complement, by exhaustive enumeration. Its construction G′₆ gives a 27-vertex example. So the answer was known only to lie between 12 and 27.

## Result

**Theorem.** There is a distance-critical graph on 17 vertices whose complement is not Hamiltonian. Hence the answer to Question 6.5 lies between 12 and 17.

## The graph

The vertices are:
- B = {b₀, b₁, b₂} ∪ {b₃, b₄, b₅} (two sides of size 3);
- A = {a_xy : x ∈ {b₀,b₁,b₂}, y ∈ {b₃,b₄,b₅}}, one vertex for each edge of K₃,₃ (9 vertices);
- C = {c₁, c₂}.

The edges are:
- A is a clique;
- each a_xy is adjacent to x and to y;
- c₁ is adjacent to b₀, b₁, b₂, and c₂ is adjacent to b₃, b₄, b₅;
- c₁ is adjacent to c₂.

There are no other edges. In particular B is independent, and A–C has no edges.

## Proof

**The complement is not Hamiltonian.** A is a clique of size 9 in G, so it is an independent set of size 9 in the complement. A Hamiltonian cycle on 17 vertices can contain at most ⌊17/2⌋ = 8 vertices of an independent set.

**G is distance-critical.** G is connected with diameter 2. So a vertex v is critical as soon as some nonadjacent pair u, w has v as its *only* common neighbour, because deleting v then raises d(u,w) from 2.

- **v = a_xy:** take the pair (x, y). They are nonadjacent, since B is independent. Their common neighbours in A are only a_xy, because each A-vertex has exactly two B-neighbours and the pairs are distinct. In B there are none (B is independent). In C there are none, because c₁'s neighbourhood lies on one side and c₂'s on the other, while x and y are on opposite sides.
- **v = b_j, with j on c₁'s side, say:** take the pair (c₁, a), where a = a_{b_j y} for some y on the other side. They are nonadjacent. Their common neighbours: c₁'s neighbours are b₀, b₁, b₂, c₂, and a's neighbours are A ∖ {a}, b_j, y. The only shared one is b_j. The other side is symmetric.
- **v = c₁:** take the pair (b₀, c₂). They are nonadjacent. The neighbours of b₀ are c₁ and the a_{b₀ y}; the neighbours of c₂ are c₁ and b₃, b₄, b₅. The only shared one is c₁. The same argument works for c₂ with the pair (b₃, c₁). ∎

## How it was found

Generalising the thesis's G′_m: A is a clique with one vertex for each edge of a graph Q on B. It certifies non-Hamiltonicity once |A| > n/2. Each A-vertex is the unique common neighbour of the two ends of its edge. B-vertices and C-vertices are made critical through a small clique C, where each b has exactly one C-neighbour and the C-classes are independent in Q.

Writing s = |B| + |C|, we need |Q| = |A| > s. When Q is properly colourable with |C| colours, Q = K₃,₃ with |C| = 2 gives |A| = 9 > 8 = s, so n = 17. Taking Q = K_m for m ≥ 6 with |C| = m recovers the thesis's G′_m. This scheme can't go below 17, because it needs an |C|-colourable graph on |B| vertices with more than |B| + |C| edges.

## Checks

- `edges.txt` lists the 61 edges on vertices 0–16, with a key to the names used above.
- `verify.py` builds the graph with networkx. It confirms connectivity, diameter 2, that every vertex is critical (by deleting each vertex and recomputing all distances), and that the complement has no Hamiltonian cycle (exact subset dynamic programming). Output is in `verify_output.txt`.
- `sat_search_diam2_clique.py` is a SAT search (CaDiCaL via PySAT). It finds no diameter-2 distance-critical graph containing a clique on more than half the vertices for n = 13 and 14 (`sat_output.txt`). n = 12 was also unsat in a related run. This rules out smaller examples of this particular kind only. It is not a full lower bound, since smaller examples could have diameter ≥ 3 or a complement that fails to be Hamiltonian for another reason.

## Prior art

The thesis gives the range [12, 27]. The 10m-u open-problems catalogue lists the question as open (Q18). It notes that the 2025 Cooper–Tauscheck paper and later searches gave no resolution. The arXiv version of Cooper and Tauscheck, *Distance Critical Graphs* (arXiv 2405.09656), and its Lean formalization (google-deepmind/formal-papers-2024) do not discuss complements' Hamiltonicity. Two Zenodo records on distance-critical graphs (24664152 and 24800644, S. Schubr, Nov–Dec 2026) answer other questions from the paper's Section 6, not this one. No smaller example was found on the web, in GitHub code search, or among deleted Zenodo records (checked 2026-12-26).

## Lean check

File: [DistanceCritical.lean](DistanceCritical.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean DistanceCritical.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** the example. `main` says that there is a distance-critical graph on 17 vertices whose complement is not Hamiltonian, with Mathlib's graph distance and Hamiltonicity.
- **Assumed:** nothing beyond Mathlib.
- **By hand only:** the general scheme behind the example, and the lower bound 12, which is from the thesis. The search for smaller examples is a computer search.
