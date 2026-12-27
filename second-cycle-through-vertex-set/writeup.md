# A second cycle through a prescribed vertex set

**AI-assisted proof (Claude)**

## The problem

A. K. Abu-Affash, P. Carmi and A. Parush Tzur, *Dual power assignment via second Hamiltonian cycle* (arXiv 1402.5783, 2014; later in J. Comput. System Sci. 93, 2018), state two conjectures and show that they are equivalent.

**Conjecture 2.1.** Let G = (V, E) be a finite graph and Γ ⊆ V such that G contains a cycle H whose vertex set is exactly Γ, and such that (V, E \ H) is connected. Then G contains another cycle, differing from H in at least one edge, that passes through every vertex of Γ (and possibly through other vertices).

**Conjecture 2.2.** The special case in which G consists of a Hamiltonian cycle H on V together with a connected bipartite graph with sides V and U.

They prove it when every vertex of U has degree at most 3, in some other special cases, and when |V| < 24.

**Result.** Both conjectures are true.

**Consequence in the paper.** Their Theorem 4.2 says that, if Conjecture 2.2 holds, the algorithm of Khuller, Raghavachari and Young for the smallest strongly connected spanning subgraph is a 3/2-approximation on symmetric unweighted digraphs. With the conjecture proved, that theorem becomes unconditional (they had 35/23, about 1.522). The ratio 3/2 itself was already reached by a different and more complicated algorithm of Vetta. This consequence relies on their Theorem 4.2 and is not part of the Lean file.

## The proof

Fix an edge ab of H.

**Step 1: a subgraph with the right parities.** Let K = (V, E \ H), which is connected. There is a subgraph F of K in which every vertex x ≠ a has odd degree if x ∈ Γ and even degree if x ∉ Γ. To see this, choose for each v ∈ Γ a walk in K from v to a, and add up the edges of all these walks modulo 2. A walk from v to a changes the parity only at v and at a.

Let G' = H ∪ F. Each vertex of Γ has two edges in H and the other vertices have none. So in G' every vertex x ≠ a has odd degree if x ∈ Γ and even degree otherwise.

**Step 2: a parity theorem.** *Let G' be a graph, ab an edge, and Γ a vertex set not contained in {a, b}. Suppose each vertex other than a, b has odd degree if it is in Γ and even degree if it is not. Then the number of cycles through ab that contain all of Γ is even.*

This is a theorem of Cameron and Thomassen (*Cycles containing all the odd-degree vertices*, J. Combin. Theory Ser. B, 2020), extending Thomason's theorem, where all degrees are odd. The Lean file contains its own proof, a lollipop argument, as follows.

A *state* is a path that starts with the edge ab at a and contains all of Γ. Let x be its free end and z the vertex before x. For each neighbour y ≠ a of x there is a move.

- If y is not on the path, extend the path to y.
- If y is on the path and y ≠ z, add the edge xy and delete the edge from y to its successor y⁺. The new free end is y⁺.
- If y = z and x ∉ Γ, delete x from the path. If y = z and x ∈ Γ there is no move.

Extending and deleting undo each other, and each rotation is undone by the rotation at the same vertex y. So the moves are paired off and the total number of moves is even. Since Γ is not inside {a, b}, a free end x is never a or b. The number of moves from a state is deg(x), minus 1 if x ∈ Γ, minus 1 if x is adjacent to a. By the degree condition this is odd exactly when x is adjacent to a. So the number of states whose free end is adjacent to a is even, and these states are exactly the cycles through ab that contain Γ.

**Step 3: conclusion.** H is one cycle of G' through ab that contains Γ, and Γ has at least three elements. By Step 2 there is another one. It is a cycle of G, it contains Γ, and its edge set is different from that of H. ∎

The proof gives slightly more than was asked: for each edge e of H, a second cycle exists that also uses e.

## Lean check

`SecondCycle.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles without `sorry` and uses only the axioms propext, Classical.choice and Quot.sound. Nothing is assumed.

- `SecondHamiltonian.conjecture_2_1`: Conjecture 2.1 for every finite graph, with cycles as Mathlib's `Walk.IsCycle` and "different" meaning different edge sets.
- `SecondHamiltonian.conjecture_2_2`: Conjecture 2.2 for the graph on V ⊕ U made of the bipartite graph and the cycle H.
- `SecondHamiltonian.even_closing`: the parity theorem of Step 2, counted by states.

Not in Lean: the consequence for the approximation algorithm, and the remark about a chosen edge e.

## Computer check

`check.py` lists all cycles in small random graphs. The parity theorem held on 5,053 graphs (2,781 of them with at least one cycle of the required kind), and the conjecture held on 5,378 graphs.

## Earlier work

The parity theorem is due to Cameron and Thomassen, as stated above. Their paper does not mention the conjecture. A search of the literature, of Zenodo and arXiv records and of GitHub on 27 December 2026 found no earlier proof of the conjecture. The journal version of the 2014 paper was not available to read.
