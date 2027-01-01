# Jump Schelling games with tolerance τ: no stable placement for any τ > 1/2

**AI-assisted proof (Claude)**

## The question

In the jump version of the Schelling game of Chauhan, Lenzner and Molitor ("Schelling Segregation with Strategic Agents", SAGT 2018, arXiv 1806.08713), agents of two types sit on distinct vertices of a graph and some vertices are empty. With tolerance threshold τ, an agent with s neighbours of its own type among its d occupied neighbours has cost max(0, τ − s/d), so utility min(τ, s/d). An agent with no occupied neighbour gets the worst value. An agent may jump to an empty vertex if this strictly lowers its cost. A placement is stable if no agent has such a jump.

Chauhan et al. state in Theorem 8 that stable placements exist for the u-JSG (no favourite nodes) on every graph. In their conclusion they write: "it is open whether stable placements exist for the SSG and the (cf-)JSG. We conjecture that a stable placement exists for all variants."

Agarwal, Elkind, Gan, Igarashi, Suksompong and Voudouris ("Schelling games on graphs", Artificial Intelligence 2021) give a jump game with only strategic agents and no equilibrium (their Theorem 3.2, threshold 1). Their footnote 3 says this "corrects a result of Chauhan et al. [2018, Theorem 8]". In the conclusion they add: "one can verify that for k = 2, Theorem 3.2 holds for any τ ∈ (3/4, 1)". Echzell et al. (WINE 2019, arXiv 1907.07513) show that improving-response dynamics need not converge in the jump game for any τ in (0, 1). Their Conjecture 1 states that "Equilibria are not guaranteed to exist in all cases for which we constructed IRCs."

So for two types, non-existence was known for τ in (3/4, 1].

## Result

**Theorem.** Let H be the 9-vertex graph in which {0, 1, 2} and {6, 7, 8} span a complete bipartite graph K_{3,3}, plus the pendant edges 3–6, 4–7 and 5–8 (H is connected). Place 4 agents of each type, leaving one vertex empty. Then for every τ > 1/2, no placement is stable.

One graph works for the whole range (1/2, 1]. The jumps used strictly lower the first entry of the cost vector, so the placements stay unstable whatever favourite nodes the agents have (JSG, cf-JSG). This refutes Chauhan et al.'s conjecture for the jump game at every τ > 1/2. It proves only the two-type jump case of Echzell et al.'s Conjecture 1 for τ > 1/2. For τ ≤ 1/2 the question stays open. For the swap version, see the companion entry [swap-schelling-threshold-half](../swap-schelling-threshold-half/writeup.md): there, stable placements exist on every graph if and only if τ ≤ 1/2.

## Proof

There are 9 · C(8,4) = 630 placements. In each one, some agent has same-type fraction f ≤ 1/2 and can jump to the empty vertex to get a strictly larger fraction f′. For τ > 1/2 that jump is improving: the old utility is f itself, since f ≤ 1/2 < τ, and the new utility min(τ, f′) is larger than f. The certificate was found by computer ([scripts/jcert.py](scripts/jcert.py)). The Lean file checks it for all placements.

## Lean

[lean/Jump.lean](lean/Jump.lean) (143 lines, Lean 4 with Mathlib, standard axioms only: propext, Classical.choice, Quot.sound).

- `JumpSch.no_stable`: for every real τ > 1/2 and every placement with 4 agents of each type, there is an improving jump. Utilities are real numbers min(τ, s/d), with s/d = 0 when d = 0.
- `JumpSch.connected`: the graph is connected.
- `JumpSch.exists_place`: such placements exist.

The certificate (an agent with fraction ≤ 1/2 and a jump that raises it) is checked over all 3^9 colourings by `decide +kernel`. A short lemma turns it into an improving jump for every τ > 1/2.

## Computer evidence

[scripts/jp.c](scripts/jp.c) checks every placement (every split into two types, every number of empty vertices) of every connected graph read in graph6.

- Up to 8 vertices, every jump game has a stable placement at every tested τ ≤ 2/3. On 6 and 7 vertices the first failures come just above 2/3.
- On 9 vertices, exactly two graphs give games with no stable placement at τ = 0.51: H (graph6 `H??FfRc`) and `H?BeeQF`, both with 4 + 4 agents and one empty vertex.
- At τ = 1/2, 2/5, 1/3, 1/4, 1/5 and 1/10, every jump game on up to 9 vertices has a stable placement.

## Earlier claims

The same searches as for the swap version were run (works citing the SAGT 2018, WINE 2019, AAAI 2020 and AIJ 2021 papers, the most recent ones text-searched, among them arXiv 2105.06561, 2302.12107, 2305.17757 and 2505.10005; GitHub issue, code and README searches; indexes of AI-written preprints and results; DataCite), plus topic searches for jump Schelling games. Nothing found. Before this result, the known range for two types was the AIJ remark (3/4, 1).
