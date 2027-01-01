# One-versus-one Schelling games on Δ-regular graphs: jumps converge exactly when τ ≤ 1/(Δ−1) (Δ ≥ 4), swaps converge for τ ≤ 2/Δ

**AI-assisted proof (Claude)**

## The question

Echzell, Friedrich, Lenzner, Molitor, Pappik, Schöne, Sommer and Stangl, *Convergence and Hardness of Strategic Schelling Segregation* (WINE 2019; arXiv 1907.07513, only version v1), study Schelling games with k ≥ 3 agent types. In the one-versus-one variant (1-1-JSG for jumps, 1-1-SSG for swaps), an agent compares the number of neighbours of its own type only with the largest group of neighbours of a single other type. Its ratio is own/(own + largest other group), and its cost is max(0, τ − ratio), or τ if it has no neighbouring agents. In the jump game an agent may move to any empty vertex if this strictly lowers its cost.

On Δ-regular graphs their Table 1 shows convergence of improving response dynamics for the 1-1-JSG when τ ≤ 1/Δ (Theorem 10), and an improving response cycle when τ > 2/Δ (Theorem 11). The conclusion says: "It remains open whether IRD always converge for the 1-1-SSG with τ ∈ (1/Δ, 6/Δ), and for the 1-1-JSG with τ ∈ (1/Δ, 2/Δ)."

## The answer

For the jump game and every Δ ≥ 4, the threshold is 1/(Δ−1):

- **Theorem 1 (convergence).** On every Δ-regular graph with Δ ≥ 3, for every 0 < τ ≤ 1/(Δ−1) and any number of types, improving response dynamics always stop: no sequence of improving jumps returns to its start, so every such sequence is finite.
- **Theorem 2 (cycle).** For every Δ ≥ 4 and every τ in (1/(Δ−1), 1) there is a connected Δ-regular graph with an improving response cycle of six jumps.

So for Δ ≥ 4 the open range (1/Δ, 2/Δ) is settled: convergence on (1/Δ, 1/(Δ−1)], cycles on (1/(Δ−1), 2/Δ). For Δ = 3, Theorem 1 gives convergence for τ ≤ 1/2; τ ∈ (1/2, 2/3) stays open, and so does τ = 2/3 itself, which neither of the paper's statements covers (its cycle needs τ > 2/Δ).

- **Theorem 3 (swap game).** On every Δ-regular graph, for every 0 < τ ≤ 2/Δ and any number of types, improving response dynamics of the 1-1-SSG always stop. (A swap exchanges two agents of different types and must strictly lower both costs. Swapping two agents of the same type leaves the placement unchanged, so no such swap can improve anyone, and requiring different types loses nothing.)

This settles the part (1/Δ, 2/Δ] of the open range (1/Δ, 6/Δ) for swaps. L. Molitor's dissertation *Strategic Residential Segregation* (University of Potsdam), Theorem 3.6, lowers the swap cycle threshold to τ ≥ 5/(Δ−1), which is below 6/Δ when Δ ≥ 7; so the swap question stays open for τ between 2/Δ and min(6/Δ, 5/(Δ−1)).

## Proof of Theorem 1

Fix 0 < τ ≤ 1/(Δ−1). For an agent of type t at vertex v let a be its number of own-type neighbours and m the largest number of neighbours of one other type.

1. If a ≥ 2, the ratio is a/(a+m) ≥ 2/Δ ≥ 1/(Δ−1) ≥ τ, so the cost is 0 and the agent cannot improve.
2. If a = 1 and m ≤ Δ−2, the ratio is at least 1/(Δ−1), so again the cost is 0. So a discontent agent with a = 1 has all Δ neighbours occupied: one of its own type and Δ−1 of a single other type s.
3. A jump to a vertex where the mover has no own-type neighbour gives cost τ, which is never lower than the current cost. So after an improving jump the mover has a′ ≥ 1 own-type neighbours.
4. Let M be the number of edges joining two agents of the same type. An improving jump changes M by a′ − a, which is at least 0 by steps 1 and 3, and is 0 only when a = a′ = 1. If a = a′ = 1, the cost drops from τ − 1/Δ to max(0, τ − 1/(1+m′)), so m′ ≤ Δ−2.
5. Suppose improving jumps return to their start placement. Then M returns to its starting value, so by step 4 every jump has a = a′ = 1. Look at the first jump, from u. By step 2 all neighbours of u are occupied, with Δ−1 of them of one type s.
6. While u is empty, none of its neighbours can move: a mover has all its neighbours occupied (step 2), and u is one of them. Nobody can jump into u either: a mover of type s would have Δ−1 ≥ 2 own-type neighbours there, and a mover of any other type would see Δ−1 > Δ−2 neighbours of type s, against step 4. So u stays empty forever, and the start placement, where u was occupied, never returns.

Because the placements are finite, no cycle means every improving sequence is finite. For τ ≤ 1/Δ the statement is the paper's Theorem 10.

## Proof of Theorem 3

Fix 0 < τ ≤ 2/Δ. Agent A of type t at x swaps with agent B of type r ≠ t at y. Write a, b for their numbers of own-type neighbours before the swap and a′, b′ after it, and m_A, m_B, m′_A, m′_B for their largest groups of one other type before and after.

1. If a ≥ 2, A's ratio is a/(a+m_A) ≥ a/Δ ≥ 2/Δ ≥ τ, so its cost is 0 and it cannot improve. So a, b ≤ 1.
2. After the swap each has an own-type neighbour, since otherwise its cost would be τ, the largest possible. If a = 1, then a′ ≥ 1. So a′ ≥ a, with equality only when a = a′ = 1, and likewise for B.
3. The number M of same-type edges changes by (a′ − a) + (b′ − b) (also when x and y are adjacent). By step 2 this is at least 0, and it is 0 only when a = a′ = b = b′ = 1.
4. Suppose a = a′ = b = b′ = 1. With one own neighbour before and after, A improves only if m′_A < m_A, and B only if m′_B < m_B. Let e be 1 if x and y are adjacent and 0 otherwise. At x, A sees 1 + e agents of type r, because B sees exactly one r there after the swap. B at x sees 1 + e agents of type t. Every other type has the same count for both. So each group A saw at x has a group of equal size among the groups B sees at x after the swap, and m_A ≤ m′_B. In the same way m_B ≤ m′_A. Then m_A ≤ m′_B < m_B ≤ m′_A < m_A, a contradiction.
5. So every improving swap raises M. Since M is bounded, the dynamics stop.

Steps 3 and 4 fail above 2/Δ: there an agent with two own neighbours can be discontent, and local count checks find improving swaps where one agent goes from 0 to 1 own neighbour and the other from 2 to 1, leaving M unchanged.

## The example for Theorem 2

**Degree 4.** The graph H has vertices 0 to 8 and edges 03 04 06 07 13 15 16 18 24 25 27 28 36 37 46 48 57 58. It is 4-regular. There are three types A, B and C with two agents each, and three empty vertices. Start: C at 0 and 7, B at 1 and 3, A at 4 and 8; vertices 2, 5 and 6 are empty.

The cycle: B jumps 3 to 5, A jumps 8 to 6, C jumps 0 to 2, B jumps 5 to 3, A jumps 6 to 8, C jumps 2 to 0. After six jumps the start placement returns.

At every step the mover sees one neighbour of its own type and two of one other type before the jump (ratio 1/3). After the jump it sees one neighbour of each type (ratio 1/2). So its cost falls from τ − 1/3 to max(0, τ − 1/2), which is a strict drop exactly when τ > 1/3. For instance, in the first step B at 3 sees B at 1 and C at 0 and 7, and at 5 it sees B at 1, C at 7 and A at 8.

**Degree Δ = s + 4.**
1. Each mover has a stationary agent of another type adjacent to both of its positions: C at 7 for B (positions 3, 5), B at 1 for A (positions 8, 6), A at 4 for C (positions 0, 2).
2. Add s more stationary agents of that same type, each adjacent to both positions of that mover. Then before each jump the mover sees 1 own and s + 2 of one other type (ratio 1/(s+3) = 1/(Δ−1)). After the jump it sees 1 own, s + 1 of that type and 1 of the third type (ratio 1/(s+2)). The jump is improving exactly when τ > 1/(Δ−1).
3. This base graph has maximum degree Δ. To make it Δ-regular, take s + 3 copies of it, with only copy 0 occupied (for Δ = 4 the 9-vertex graph itself is already 4-regular and connected). Join the copies of each extra agent's vertex to each other (a complete graph on the copies). Join the copies of vertices 1, 4 and 7 by the complement of a cycle through the copies. The six positions get no edges between copies. Every vertex then has degree exactly Δ. Empty vertices count in no ratio, and vertices of copy 0 have all their neighbours in copy 0, so the cycle is unchanged.

## Lean

**Theorem 1:** JSGGap.lean (692 lines for Theorems 1 and 3, standard axioms only). It works on any finite Mathlib `SimpleGraph` that is Δ-regular, with any finite type set, the same one-versus-one cost (τ if no neighbouring agents) and jumps to empty vertices. `JSGGap.no_improving_cycle`: for Δ ≥ 3 and 0 < τ ≤ 1/(Δ−1), a sequence of improving jumps of length L ≥ 1 never ends at its start placement. `JSGGap.fip`: there is no infinite sequence of improving jumps.

Main steps: `step_data` (steps 1 to 4), `S_jump` (the change of the same-type edge count), and the invariant in the proof of `no_improving_cycle` (step 6).

**Theorem 3:** in the same file. `JSGGap.swap_S_lt`: for 0 < τ ≤ 2/Δ every improving swap strictly raises the same-type edge count. `JSGGap.swap_no_improving_cycle` and `JSGGap.swap_fip`: no cycle, and no infinite sequence of improving swaps. Main steps: `swap_data` (steps 1, 2 and the ratio comparison), `S_swap` (step 3), `side` (step 4).

**Theorem 2:** JSG11.lean (585 lines, standard axioms only). It defines placements, neighbour counts, the one-versus-one cost with the isolated case, and jumps, as in the paper. With three types, the largest other group is the larger of the two other types' counts.

- `JSG11.irc_regular`: for every s ≥ 0 and every real τ > 1/(s+3), the host graph is symmetric, loopless and (s+4)-regular, and each of the six jumps strictly lowers the mover's cost and the six jumps return to the start placement.
- The paper assumes a connected graph. `JSG11.GH_connected`: the host graph is connected for s ≥ 1 (Δ ≥ 5); the extra agents' vertices join all copies. For s = 0 the host is three disjoint copies, so Δ = 4 is covered instead by `irc4` on the 9-vertex graph, which is connected (`JSG11.G4_connected`).
- `JSG11.irc4` and `JSG11.irc5`: the same cycle for τ > 1/3 on the 9-vertex 4-regular graph and on an 18-vertex 5-regular graph, computed directly.
- Main steps: `cntV_G` (counts in the base graph for general s), `cntV_H` (copy 0 sees only base neighbours), `adjH_regular`, `card_cyc`.

## Computer searches (evidence only)

- The general construction was also replayed by computer for Δ = 4 to 10 (code/gen.py, using a different regular completion).
- Jump game, three types: every connected 3-regular graph on 6, 8 and 10 vertices at τ = 2/5 and 3/5, every 4-regular graph on 9 vertices at τ = 3/10 and 2/5 with several type counts, and on 10 vertices at τ = 13/50 (counts 2, 2, 2); 5- and 6-regular graphs on 10 vertices at a few τ. The only cycle found is the one above (9 vertices, counts 2, 2, 2, at τ = 2/5). None was found at any τ ≤ 1/(Δ−1), as Theorem 1 now explains.
- Swap game: random improving-swap walks on random regular graphs of degree 4 to 8 (up to 20 vertices, up to 9 types) at τ between 2/Δ and 3/4 never cycled (code/sw.c).
- Swap game, τ just below 1: every connected 3-regular graph on 6, 8 and 10 vertices and every 4-regular graph on 7 to 9 vertices, with several type counts; random walks on random regular graphs of degree 3 to 6 with up to 16 vertices. No cycle found. Code in code/.

## Earlier claims

We found no earlier proof. Molitor's dissertation (read through a page-reading tool; its open-problems section was not visible) restates the jump results of the paper (convergence for τ ≤ 1/Δ, cycles for τ > 2/Δ) and improves the swap cycle bound as noted above; it does not treat the ranges settled here. Searched: the 52 citing works listed by OpenAlex (titles; the entropy-potential paper arXiv 2606.14428 read for the one-versus-one model, not mentioned), GitHub code, issue and README searches, the usual collections of AI-written results, Z. He's catalogue, DataCite and OpenAlex title search. The WINE version (Springer) could not be read from here; arXiv has only v1.
