# A 15-vertex fully blocked digraph and a 25-vertex counterexample to the monotone 3-cycle flip conjecture

**AI-assisted proof (Claude)**

## The question

An *edge-flip* reverses one edge of a simple oriented graph. Unger and Krebs (MCMC sampling of directed flag complexes with fixed undirected graphs, Journal of Applied and Computational Topology, 2024, Conjecture 4) conjectured that every simple oriented graph can be flipped, one edge at a time, to a graph with no directed 3-cycles, so that the number of directed 3-cycles never goes up along the way. They proved it for complete oriented graphs.

Bom, Unger and Vogtenhuber (arXiv 2510.22862, 2025) refuted it. Their tool is the *fully blocked digraph* (FBD-graph): a nonempty simple oriented graph with no directed 3-cycle in which every edge (a, b) has a detour a → c → b, so that flipping any edge creates a directed 3-cycle. Their FBD-graph has 12,276 vertices and 98,208 edges (1,888 vertices after the reduction in their appendix). In every edge at most 516 (later 34) 3-cliques meet; they show that an FBD-graph needs some edge in at least three 3-cliques. Section 5 of their paper asks:

1. Are there smaller FBD-graphs?
2. Can the largest number of 3-cliques on one edge be brought down to the lower limit of three?

## Results

**Theorem 1.** The Cayley digraph G15 of the cyclic group Z/15 with connection set {1, 2, 4, 8} (edges x → x + s) is an FBD-graph with 15 vertices and 60 edges, and every edge lies in exactly three 3-cliques. This answers both questions: an FBD-graph about 800 times smaller (and, by the SAT search below, of the smallest possible order), which meets the lower limit of three exactly, on every edge.

**Theorem 2.** The Cayley digraph G25 of Z/25 with connection set {1, 2, 3, 4, 6, 7, 13} (25 vertices, 175 edges) has 25 directed 3-cycles, and flipping any one of its edges strictly increases the number of directed 3-cycles. So no flip sequence along which the count never goes up can even start, and the conjecture fails for this graph, in both its strict and its non-strict reading.

**Computer facts (not in Lean).**
- A SAT search (fbd_sat.py, CaDiCaL through pysat) finds no FBD-graph with 14 or fewer vertices (14 vertices took about 38 minutes). So 15 is the smallest possible number of vertices, and G15 is a smallest FBD-graph. This minimality is a computer result only; Lean does not check it.
- An exhaustive search over every Cayley digraph of every abelian group of order below 25 (cayley_counterexample_search.py) finds no graph with the property of Theorem 2. So G25 is the smallest counterexample among abelian Cayley digraphs. Smaller counterexamples of other kinds were not searched for.

## Proofs

**Theorem 1.** Write S = {1, 2, 4, 8}. Multiplication by 2 maps S onto itself (8 · 2 = 16 = 1 mod 15), so it is an automorphism of G15 that permutes the four edge types in a cycle.
- *Simple.* No s + t with s, t in S equals 15 (the possible sums are 2, 3, 5, 9, 4, 6, 10, 8, 12, 16), so there are no 2-cycles, and 0 is not in S, so there are no loops.
- *No directed 3-cycle.* A 3-cycle needs s + t + u = 0 mod 15 with s, t, u in S. These sums lie between 3 and 24, so the sum would have to be 15 = 8 + 4 + 2 + 1, which needs four different powers of two. Three powers of two, repeats allowed, never sum to 15.
- *Fully blocked.* Each s in S is a sum of two elements of S: 2 = 1 + 1, 4 = 2 + 2, 8 = 4 + 4, 1 = 8 + 8 (mod 15). The edge x → x + s therefore has the detour x → x + s/2 → x + s.
- *Exactly three 3-cliques per edge.* By the automorphisms x → x + t and x → 2x it is enough to look at the edge 0 → 1. In the underlying graph the neighbours of 0 are ±1, ±2, ±4, ±8 = {1, 2, 4, 7, 8, 11, 13, 14} and those of 1 are {0, 2, 3, 5, 8, 9, 12, 14}. The common neighbours are exactly 2, 8 and 14, so the edge lies in three 3-cliques.

**Theorem 2.** In a Cayley digraph Cay(Z/m, S) with S ∩ (−S) empty, flipping the edge x → x + s
- destroys the directed 3-cycles through that edge: one for each pair (a, b) in S × S with s + a + b = 0; call their number c(s);
- creates the directed 3-cycles through the new edge x + s → x: one for each pair (a, b) in S × S with a + b = s (the path x → x + a → x + s); call their number d(s).

Every other 3-cycle is unchanged, so the count changes by d(s) − c(s). For S = {1, 2, 3, 4, 6, 7, 13} in Z/25:

| s | 1 | 2 | 3 | 4 | 6 | 7 | 13 |
|---|---|---|---|---|---|---|---|
| d(s), cycles created | 1 | 1 | 2 | 3 | 3 | 4 | 2 |
| c(s), cycles destroyed | 0 | 0 | 0 | 0 | 2 | 0 | 1 |

So every flip increases the count, by 1 to 4, and the graph has 3-cycles (6 + 6 + 13 = 25). For example, 6 = 3 + 3 = 2 + 4 = 4 + 2 gives d(6) = 3, and 6 + 6 + 13 = 6 + 13 + 6 = 25 gives c(6) = 2.

## Lean

lean/FullyBlocked.lean (Lean 4, Mathlib) proves everything stated as a theorem above from the definitions, with only the standard axioms (propext, Classical.choice, Quot.sound): no sorry, no native_decide.
- Definitions: `Oriented`, `flip`, `cyc` (directed 3-cycles), `flips` (a list of flips applied in order), `MonotoneSeq` (each step flips an existing edge and the count does not go up), `Blocked`, `NoThreeCycle`, `IsFBD`, `cliques`, `cay` (Cayley digraph of Z/m).
- `FlipFBD.flip_creates_cycle`: in an FBD-graph every flip creates a directed 3-cycle.
- `FlipFBD.fbd15`: G15 is an FBD-graph. `FlipFBD.cliques15`: every edge of G15 is in exactly three 3-cliques.
- `FlipFBD.cyc_flip_cay`: translation invariance, which reduces flips of a Cayley digraph to flips of edges at 0.
- `FlipFBD.counterexample25` (main theorem): G25 is a simple oriented graph with a directed 3-cycle, and for every flip sequence L with `MonotoneSeq G25 L`, the final graph still has a directed 3-cycle.
- The finite checks are done by `decide +kernel`. The whole file compiles in about 5 minutes.

## Earlier claims

None found (27 December 2026): Z. He's catalogue, GitHub repository, code and issue searches (arXiv id, "FBD-graph", "fully blocked digraph"), DataCite and a web search. The paper itself (arXiv v1, October 2025) announces a full version with further results, which may contain smaller examples; we have not seen one.

## Files

- lean/FullyBlocked.lean: the Lean proof.
- check.py: plain recount of both graphs from the definitions.
- fbd_sat.py: SAT search for FBD-graphs on n vertices.
- cayley_counterexample_search.py: exhaustive search over abelian Cayley digraphs of order below 25.
