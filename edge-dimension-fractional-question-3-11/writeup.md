# Edge dimension and fractional edge dimension: a negative answer to Question 3.11 of Yi

**AI-assisted proof (Claude)**

**Lean status:** Complete for the counterexample to the second part of Question 3.11 (`EdgeDim.question_3_11_false`). The first part of Question 3.11 stays open. The examples for Question 3.10 are computed, not in Lean.

## The question

Eunjeong Yi, *On the edge dimension and fractional edge dimension of graphs* (arXiv:2103.07375; Discrete Mathematics, Algorithms and Applications, 2022), ends Section 3 with two questions.

- **Question 3.10.** Are there graphs with dim(G) = edim(G) and dim\_f(G) ≠ edim\_f(G)? Are there graphs with dim(H) ≠ edim(H) and dim\_f(H) = edim\_f(H)?
- **Question 3.11.** Does dim(G) > edim(G) imply dim\_f(G) ≥ edim\_f(G)? Similarly, does dim(G) < edim(G) imply dim\_f(G) ≤ edim\_f(G)?

The definitions are the paper's. For vertices x ≠ y, R{x,y} = {z : d(x,z) ≠ d(y,z)}. For edges e ≠ f, R{e,f} = {z : d(z,e) ≠ d(z,f)}, where d(z,uv) = min(d(z,u), d(z,v)). The metric dimension dim(G) and the edge dimension edim(G) are the least sizes of vertex sets meeting every R{x,y}, or every R{e,f}. The fractional versions dim\_f and edim\_f are the least values of g(V) over functions g : V → [0,1] with g(R{x,y}) ≥ 1, or with g(R{e,f}) ≥ 1.

## Result

**Theorem.** The second implication in Question 3.11 is false. Let G be the connected graph on vertices 0, …, 8 with the 12 edges

> 05, 07, 08, 16, 17, 26, 28, 36, 38, 48, 57, 58  (graph6 `H?ABeI{`).

Then dim(G) = 3 < edim(G) = 4, but dim\_f(G) = 3 > edim\_f(G) = 5/2.

**Proof.**

- **dim(G) = 3.** The set {2, 4, 5} resolves G, and no set of two vertices does. Both are finite checks against the distance table.
- **edim(G) = 4.** The set {0, 1, 2, 3} resolves all pairs of edges, and no set of three vertices does.
- **dim\_f(G) ≥ 3.** The sets R{0,5} = {0,5}, R{2,3} = {2,3} and R{1,4} = {1,4,6,7,8} are disjoint, and together they cover V. So any resolving function has g(V) ≥ 1 + 1 + 1. The indicator of {2,4,5} gives equality.
- **edim\_f(G) ≤ 5/2.** Put g = 1/2 on {0,1,2,3,5} and 0 elsewhere. Every R{e,f} contains at least two of these five vertices, so g(R{e,f}) ≥ 1.
- **edim\_f(G) ≥ 5/2.** Use the four edge pairs (07,57), (16,26), (16,36) and (26,36). Their sets R{e,f} are {0,5}, {1,2,4,7,8}, {1,3,4,7,8} and {2,3}. Add the first inequality to half of each of the other three. The left side is g of every vertex except 6, so g(V) ≥ 1 + 3/2.

The graph has a pendant vertex 4 at 8, two triangles 0-5-7 and 0-5-8, and a vertex 6 joined to 1, 2 and 3. Exhaustive search finds no counterexample on 8 or fewer vertices. On 9 vertices there are exactly five connected counterexamples, and in all five dim = 3 and edim = 4.

**Question 3.10, both parts: yes** (a small observation, computed and not in Lean).

- The house graph (a 5-cycle with one chord, edges 02,03, 04, 13, 14, 24) has dim = edim = 2, but dim\_f = 3/2 and edim\_f = 2.
- The diamond K₄ − e has dim = 2 ≠ edim = 3, but dim\_f = edim\_f = 2.

There are many more examples: 4,580 connected graphs on 9 vertices with dim ≠ edim and dim\_f = edim\_f, and 2,477 with dim = edim and dim\_f ≠ edim\_f.

## What stays open

- The first implication of Question 3.11, that dim(G) > edim(G) gives dim\_f(G) ≥ edim\_f(G). It holds for every connected graph on at most 9 vertices (exhaustive search), so we neither prove nor refute it.
- Questions 2.13, 2.18 and 2.19.

## Lean

`lean/EdgeDim.lean` has 345 lines, sha256 `3304a5b9…`. It compiles in about 30 s with Lean 4.36 and Mathlib, and uses only the standard axioms (propext, Classical.choice, Quot.sound).

- **Definitions.** Graph distance is Mathlib's `SimpleGraph.dist`. The vertex-to-edge distance uses `Sym2.lift` with min. `dim` and `edim` are `sInf` of the sizes of resolving sets. `dimf` and `edimf` are real `sInf` over resolving functions into [0,1].
- **`EdgeDim.question_3_11`.** `G.Connected ∧ dim G = 3 ∧ edim G = 4 ∧ dimf G = 3 ∧ edimf G = 5/2`.
- **`EdgeDim.question_3_11_false`.** `¬ ∀ H : SimpleGraph (Fin 9), H.Connected → dim H < edim H → dimf H ≤ edimf H`.
- **How the distances are checked.** A general lemma, `dist_eq_table`, identifies `SimpleGraph.dist` with an explicit table. The lemma needs three facts about the table: it is 0 on the diagonal, each vertex has a neighbour one step closer to the start, and the table is 1-Lipschitz along edges. The finite facts are then checked by `decide`.

## How it was found

The search computed dim and edim by brute force and the fractional values by linear programming, over all connected graphs up to 9 vertices (nauty `geng`). The exact values were then confirmed with matching rational primal and dual solutions (`scripts/exact_lp_check.py`). Scripts: `scripts/search_small_graphs.py` (reads graph6 lines from standard input, for example from `geng -c 9`) and `scripts/exact_lp_check.py` (run with graph6 strings as arguments, for example `python3 exact_lp_check.py 'H?ABeI{'`; it imports the functions of the first script).

## Earlier work

No earlier answer was found.

- **Citing works.** OpenAlex lists 7 papers citing the journal version. They are the metric-dimension survey arXiv:2107.04877, a 2025 survey chapter, a fuzzy-graph paper, fractional local edge dimensions (2023), snowflake graphs, fractional k-clique dimension of coronas, Zhang–Bi "The fractional edge dimension of graphs" (2025; it computes values for prisms, antiprisms and webs), and the K-edge metric dimension. The survey, the only one on arXiv, was searched in full text: it mentions fractional edge dimension only in passing and not these questions. For the others we read the abstracts, and none mentions these questions.
- **GitHub.** Issue, pull request and code searches found the paper only in Google DeepMind's formal-papers-2021 Lean formalization, whose README (29 December 2026) lists Questions 3.10 and 3.11 as open research questions.
- **Other sources.** Nothing was found in indexes of AI-written preprints and results, or in OpenAlex title searches.
- **Not checked.** The full texts of the 2025 survey chapter and of Zhang–Bi were not read.
