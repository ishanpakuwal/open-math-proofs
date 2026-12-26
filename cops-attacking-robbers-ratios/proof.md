# Every rational in [1, 2] is a ratio cc(G)/c(G)

**AI-assisted proof (Claude)**

**Problem.** F. Brendle, A. Lacaze-Masmonteil and T. Ueckerdt, *The game of Cops and Attacking Robbers: when the cops need backup*, arXiv:2612.35905 (21 Dec 2026), Question 7.3: let A = {cc(G)/c(G) : G connected}. Is the closure of A equal to [1, 2]?

Here c(G) is the cop number and cc(G) the cop number when the robber may attack (move onto a vertex holding a cop and remove one cop). They prove c ≤ cc ≤ 2c, graphs with (c, cc) = (k, 2k) for all k (Theorem 3.8) and (k, ⌈3k/2⌉) (Theorem 4.11).

**Status of the question (checked 26 Dec 2026).** The density statement (closure = [1, 2]) was already claimed on GitHub by `pranavbijwe/brendle-cops-attacking-robbers-dense-ratios` (gluing, values within bounded error) and in `blakestone-x/math` (a different gluing; its notes say it does not give exact values). Neither claims exact values. The theorem below is a strengthening that we did not find anywhere.

## Theorem
For all integers k ≥ 2 and 1 ≤ j ≤ k−1 there is a finite connected graph G with c(G) = k and cc(G) = k + j.

**Corollary.** A = Q ∩ [1, 2]. Indeed A ⊆ [1,2] by c ≤ cc ≤ 2c; ratio 1 comes from K_1 (or any graph with a universal vertex), ratio 2 from Theorem 3.8 of the paper, and p/q with q < p < 2q from the theorem with k = q, j = p − q. In particular the closure of A is [1, 2], answering Question 7.3 with exact values.

## Construction (a variant of the paper's Construction 3.6)
Fix a prime q ≥ k. Let H be a k-regular graph of girth ≥ 5 with a proper edge colouring φ: E(H) → {1,…,k} (e.g. the incidence graph of a TD(q,q), restricted to k colour classes, as in the paper). Let (X, groups L_1..L_k, blocks) be a TD(k, q): q² blocks, each point lies in q blocks, two points of different groups lie in exactly one block.

* **Copies.** For each block B take a copy H_B of H. Let H* be their union.
* **Mid-vertices, colours 1..j only.** For each i ≤ j, each point x ∈ L_i and each edge e of colour i, add m_x(e), adjacent to both ends of the copy of e in every H_B with x ∈ B (2q vertices). Add s_1,…,s_j, with s_i adjacent to all mid-vertices of colour i.
* **Guards.** For every vertex u of H* add a vertex g(u) adjacent to u, and one hub h adjacent to all g(u).

So a vertex v ∈ H_B has k neighbours in H_B, j mid-vertex neighbours (one of each colour i ≤ j, namely m_{x_i}(e_i) where x_i is B's point of colour i and e_i the colour-i edge at v), and g(v). G is connected.

**Facts.**
1. *G has no 4-cycle.* H* ∪ mids ∪ {s_i} is a subgraph of the paper's graph G_k. That G_k has no C4 is proved in the paper (proof of Prop. 3.7); I re-read that argument but did not rewrite it here, so the theorem relies on it. In outline: two mids share at most one neighbour in H* (different colours meet in one block and their edges share at most one vertex; same colour share none, since the colouring is proper and same-group points share no block); mids form an independent set; the s_i have disjoint neighbourhoods; and a mid adjacent to u and w on a path uvw in H would force a triangle in H. Independently, `general.py` checks that the whole graph G has no C4 in all 10 instances tested. A 4-cycle through g(u) would need its two neighbours u and h to have a second common neighbour, but u and h have only g(u) in common; h's neighbours are only guards.
2. Let G' = H* ∪ mids ∪ {s_1..s_j}. Every vertex of G' has at least k + j neighbours in G': vertices of H* have k + j; mids have 2q + 1 ≥ k + j; s_i has q|V(H)|/2 neighbours.
3. Every vertex of G dominates at most 2q vertices of H* (H-vertex: k+1 ≤ 2q; mid: 2q; guard: 1; s_i, h: 0), and |H*| = q²|V(H)| > (k+j)·2q.

## cc(G) ≥ k + j
This is the argument of the paper's Lemma 3.1, run inside G'. Play with at most k+j−1 cops. Say a vertex x ∈ N(r) is *protected* if a cop stands on N(x) \ {x}, or at least two cops stand on x. Because G has no C4, the cops standing on one vertex y (y ≠ r) protect at most one vertex of N(r) other than y, and protect y only if there are at least two of them. So m cops on y protect at most m vertices, and all cops protect at most k+j−1 vertices of N(r). By Fact 2 the robber at r ∈ G' has an unprotected neighbour x ∈ G'. He moves there, attacking if x holds one cop. After this no cop is on or next to x, so he is not caught on the next cop move. By Fact 3 he can start at a vertex of H* that no cop dominates. Repeating forever, he is never caught.

## c(G) ≥ k
The robber stays in one copy H_B. For r ∈ H_B, any vertex y ≠ r of G is equal or adjacent to at most one vertex of N_H(r): inside H_B by girth ≥ 5; a mid-vertex is adjacent to the two ends of one edge, and both ends cannot be in N_H(r) because H has no triangles; a guard touches one vertex; s_i, h and other copies touch none. So k−1 cops cover at most k−1 of the k vertices of N_H(r). The robber always moves to an uncovered one, and by Fact 3 he can start uncovered.

## cc(G) ≤ k + j (strategy)
Place two cops on each s_i (i ≤ j) and k−j cops on h. These dominate every mid-vertex, every guard, every s_i and h, so the robber starts at some v ∈ H_B. The cops move: for i ≤ j, both cops on s_i go to m_{x_i}(e_i); for each i > j, one hub cop goes to g(u_i), where u_i is v's colour-i neighbour in H_B. Now consider each robber move.
* Stay at v, or move to u_i with i ≤ j: these are adjacent to a cop on a mid-vertex (j ≥ 1). Caught.
* Move to u_i with i > j: adjacent to the cop on g(u_i). Caught.
* Attack a mid-vertex: it holds two cops, and the one left catches him.
* Move to g(v): its neighbours are v and h. The two cops on m_{x_1}(e_1) move to v. Then from g(v): staying, he is caught by the cops on v; moving to v attacks a pair; moving to h puts him next to the cops on the guards g(u_i) (k−j ≥ 1 of them). Caught.
Those are all of N[v] = {v, u_1..u_k, the j mids, g(v)}.

## c(G) ≤ k
Use the same strategy with one cop per colour: one cop on each s_i, k−j on h. In the ordinary game moving onto a cop means capture, so attacks do not arise.

Hence c(G) = k and cc(G) = k + j. ∎

## Checks (computed, not part of the proof)
* `solver.py`: an exact retrograde solver for both games, implementing the paper's rules (cops place first; the robber may not start on a cop; one attack per turn). It reproduces c(P4)=1, cc(P4)=2, c=cc=2 for C4 and C6, Petersen 3/3, and the published small examples (13-vertex c=2, cc=4; 12-vertex c=3, cc=4).
* `run21.py`: the construction for k=2, j=1 (H = C6, q = 2, 56 vertices): connected, no C4, **c = 2, cc = 3** by exhaustive solving. `run74.py`: the same for H from TD(2,2) (74 vertices): also c = 2, cc = 3.
* `general.py`: builds the graph for (k,j,q) ∈ {(2,1,2),(2,1,3),(3,1,3),(3,2,3),(4,1,5),(4,2,5),(4,3,5),(5,2,5),(5,4,5),(6,3,7)} (up to 10,637 vertices). It checks no C4, Facts 2 and 3, the single-cover property used for c ≥ k, and plays the two cop strategies against every robber start and every robber reply. All pass.

The theorem is also proved in full in Lean; see the next section.

## Lean check

File: [CopsAttackingRobbers.lean](CopsAttackingRobbers.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean CopsAttackingRobbers.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** the whole result, with both games defined from scratch. `main` gives, for all 1 ≤ j < k, a finite connected graph with c = k and cc = k + j. `ratios` says that the ratios cc/c are exactly the rational numbers in [1, 2], `closure_ratios` is the density question, and `le_and_le` is c ≤ cc ≤ 2c.
- **Assumed:** nothing beyond Mathlib.
- **By hand only:** nothing in the theorem.
