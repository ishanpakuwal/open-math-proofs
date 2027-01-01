# Swap Schelling games with tolerance τ: stable placements are guaranteed exactly when τ ≤ 1/2

**AI-assisted proof (Claude)**

## The question

Chauhan, Lenzner and Molitor ("Schelling Segregation with Strategic Agents", SAGT 2018, arXiv 1806.08713) introduced a game version of Schelling's model. Every vertex of a graph holds one agent of type A or B (in the swap version there are no empty vertices). With tolerance threshold τ ∈ (0, 1], an agent whose neighbourhood contains s agents of its own type out of deg neighbours has cost max(0, τ − s/deg); equivalently, utility min(τ, s/deg). Two agents of different types swap their vertices if both strictly lower their cost. A placement is stable if no such pair exists.

Known before:

- For τ ≤ 1/2 the swap game has an ordinal potential on every graph, so stable placements always exist (Chauhan et al., Theorem 1).
- Chauhan et al. state in their Theorem 8 that stable placements exist for the u-SSG and the cf-SSG on every graph and for every τ. In their conclusion they write: "it is open whether stable placements exist for the SSG and the (cf-)JSG. We conjecture that a stable placement exists for all variants." (Both arXiv versions, v1 and v2, say the same.)
- Agarwal, Elkind, Gan and Voudouris ("Swap Stability in Schelling Games on Graphs", AAAI 2020, arXiv 1909.02421) showed that swap equilibria need not exist when τ = 1, and remark: "one can verify that Theorem 3.1 for k = 2 holds for any τ ∈ (2/3, 1). A challenging open question is to completely characterize the topologies and the threshold values for which equilibria are guaranteed to exist". In the journal version (Agarwal, Elkind, Gan, Igarashi, Suksompong, Voudouris, "Schelling games on graphs", Artificial Intelligence 2021), Theorems 3.2 (jump games) and 3.5 (swap games) give games with only strategic agents and no equilibrium. Footnote 3 there says: "This corrects a result of Chauhan et al. [2018, Theorem 8], which claims that equilibria are guaranteed to exist for both 2-jump and 2-swap games regardless of the topology when agents have no preferred location". Their conclusion adds: "one can verify that for k = 2, Theorem 3.2 holds for any τ ∈ (3/4, 1) and Theorem 3.5 holds for any τ ∈ (2/3, 1)." So Agarwal et al. were the first to point out that Theorem 8 fails, and for the swap game it was known to fail for τ in (2/3, 1].
- Echzell, Friedrich, Lenzner, Molitor, Pappik, Schöne, Sommer and Stangl ("Convergence and Hardness of Strategic Schelling Segregation", WINE 2019, arXiv 1907.07513) built improving-response cycles for τ > 1/2 and state Conjecture 1: "Equilibria are not guaranteed to exist in all cases for which we constructed IRCs."

So for the two-type swap game the range 1/2 < τ ≤ 2/3 was open.

## Result

**Theorem 1.** For every even j ≥ 0 let G_j be the graph made of a triangle t1 t2 t3, a pendant vertex p_i attached to each t_i, and j disjoint edges u_k v_k whose ends are each joined to all three triangle vertices (2j + 6 vertices; G_j is connected). With j + 3 agents of each type, the swap game on G_j has no stable placement for every τ > (j+2)/(2j+3).

**Corollary 2.** For every τ > 1/2 there is a connected graph on which the two-type swap game has no stable placement. Together with Chauhan et al.'s Theorem 1: in the two-type swap Schelling game, stable placements exist on every graph if and only if τ ≤ 1/2.

The swaps used in the proof strictly lower the first entry of the cost vector, so the same placements stay unstable whatever favourite nodes the agents have. The theorem therefore also holds for the SSG with individual favourites and for the cf-SSG. In particular, Theorem 8 of Chauhan et al. fails for the u-SSG and the cf-SSG at every τ > 1/2 (extending Agarwal et al.'s correction), and so does their conjecture for the swap game. For the jump version, see the companion entry [jump-schelling-tolerance-half](../jump-schelling-tolerance-half/writeup.md): one 9-vertex game has no stable placement for any τ > 1/2. It proves only the two-type swap case of Echzell et al.'s Conjecture 1, not the whole conjecture.

Where Theorem 8's proof breaks: it places the type-A agents greedily, each at a vertex that maximises its ratio at the moment it is placed, and concludes that every type-A agent ends with the maximum possible ratio. The ratio was maximal only when that agent was placed. Agents placed later change it, and a swap changes the neighbourhood too (the partner moves into the vacated vertex). So "no type-A agent wants to swap" does not follow.

## Proof of Theorem 1

Write n_c = j + 3 for the number of agents of each colour. A triangle vertex t_i is adjacent to every vertex except itself and the two pendants p_k, p_l (k, l ≠ i). So an agent of colour c at t_i has

  s = (j + 2) − (number of agents of colour c on p_k and p_l), deg = 2j + 3.

Hence its same-type fraction is at most (j+2)/(2j+3) < τ: triangle agents are never satisfied, and their utility is exactly s/deg. A pendant agent has utility τ if its triangle neighbour has its colour and 0 otherwise. An agent on u_k (partner v_k) has deg 4 and s = (same-coloured triangle vertices) + [v_k has its colour].

Since the two colours have equal counts, we may assume the triangle has at least two red vertices.

**(A) An unhappy pendant.** Suppose p_i's colour differs from t_i's, and some other triangle vertex t_i' has t_i's colour. Swap p_i and t_i'. The pendant agent goes from 0 to at least (j+1)/(2j+3) > 0. The agent from t_i' gets τ at p_i (its neighbour t_i has its colour), while before it had less than τ. So every unhappy pendant sits at the unique triangle vertex of its colour.

**(B) Triangle all red.** By (A) all pendants are red, so all j + 3 blue agents sit on pair vertices. Take a blue agent on u_k and swap it with t1. The red agent had (j + 2 − 2)/(2j+3) = j/(2j+3) < 1/2. At u_k it sees t2, t3 red, so at least 2/4 = 1/2. The blue agent had at most 1/4. At t1 it sees j + 2 blue neighbours (both other pendants are red), so (j+2)/(2j+3) > 1/2.

**(C) Triangle t_a, t_b red and t_c blue, with a mixed pair.** By (A), p_a and p_b are red. Suppose some pair has u_k blue and v_k red. Swap t_a with u_k. The red agent had at most (j+1)/(2j+3) < 1/2. At u_k it sees t_b and v_k red, so 2/4 = 1/2. The blue agent had 1/4 (only t_c). At t_a it sees at least j + 1 blue neighbours, so at least (j+1)/(2j+3) > 1/4.

**(D) Triangle t_a, t_b red and t_c blue, all pairs one-coloured.** The red agents on pair vertices then come in pairs. Counting reds: 2 (triangle) + 2 (p_a, p_b) + [p_c red] + (an even number) = j + 3. Since j is even, p_c must be red. Counting blues: 1 + 0 + 2·(blue pairs) = j + 3, so some pair u_k v_k is blue. Swap p_c with u_k. The red agent had 0 (its neighbour t_c is blue). At u_k it sees t_a, t_b red, so 1/2. The blue agent had 2/4 = 1/2 (t_c and v_k). At p_c it has τ, and τ > 1/2.

Every placement falls under (A), (B), (C) or (D), so none is stable. ∎

For Corollary 2: (j+2)/(2j+3) = 1/2 + 1/(4j+6) tends to 1/2, so for τ > 1/2 take an even j with 1/(4j+6) < τ − 1/2.

The bound is sharp for this family: at τ = (j+2)/(2j+3) exactly, G_j has a stable placement (computer check, j = 0, 2, 4, 6, 8). For odd j, G_j has stable placements at every τ (j = 1, 3, 5, 7 checked), which is where the parity in (D) enters.

## Lean

[lean/Swap.lean](lean/Swap.lean) (748 lines, Lean 4 with Mathlib, standard axioms only: propext, Classical.choice, Quot.sound). Utilities are real numbers min(τ, s/deg), with s and deg defined as counts over the adjacency relation. A swap is the coloring composed with `Equiv.swap`.

- `SwapSch.no_stable`: Theorem 1 for every even j and every real τ > (j+2)/(2j+3).
- `SwapSch.connected`, `SwapSch.exists_balanced`: G_j is connected, and balanced placements exist.
- `SwapSch.no_stable_of_gt_half`: Corollary 2.
- `SwapGen.exists_stable`: the converse for τ ≤ 1/2, on every finite simple graph and for every numbers of agents of the two types. This is Chauhan et al.'s potential argument: an improving swap strictly increases the number of monochromatic edges. `SwapGen.dg_eq_degree` ties the degree used there to Mathlib's `SimpleGraph.degree`.
- `SwapSch.threshold`: stable placements exist on every finite graph, for every numbers of agents, if and only if τ ≤ 1/2.

## Computer evidence

[scripts/sw.c](scripts/sw.c) checks every placement of a graph (graph6 input) for an improving swap at given rational τ. [scripts/fam.py](scripts/fam.py) generates G_j.

- Over all connected graphs on up to 9 vertices, the only games without a stable placement at a tested τ ≤ 2/3 come from one 8-vertex graph, `GCqn~w` with 4 + 4 agents, which has none at every τ tested in (3/5, 1] (grid of step 1/360). On up to 7 vertices every game has a stable placement for every τ ≤ 2/3 tested.
- Over all connected graphs on 10 vertices, 15 games have no stable placement at τ = 7/12 and 3/5. At τ = 0.51, 11/20, 5/9 and 4/7, every 10-vertex game (every connected graph, every split of agents into two types with no empty vertices) has a stable placement. Five of these graphs (G_2 among them) have none at every τ tested in (4/7, 1], on the same grid.

## Earlier claims

Searched: the works citing the SAGT 2018, WINE 2019, AAAI 2020 and AIJ 2021 papers (OpenAlex, by title; the most recent ones on swap or tolerance Schelling games were text-searched, among them arXiv 2005.02752, 2105.06561, 2204.12599, 2305.06819, 2606.14428 and 2601.08642); GitHub issue, code and README searches; indexes of AI-written preprints and results; DataCite (Zenodo). Nothing found that settles the range 1/2 < τ ≤ 2/3. Neither source paper has a later arXiv version or a journal version that corrects Theorem 8 or settles Conjecture 1.
