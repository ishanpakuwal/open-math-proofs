# Modified Schelling games need not have an equilibrium, for any number of types k ≥ 2

**AI-assisted proof (Claude)**

## The question

Kanellopoulos, Kyropoulou and Voudouris, *Modified Schelling games* (SAGT 2020; Theoretical Computer Science 880 (2021) 1–19; arXiv 2005.12149), study jump games on a connected graph. Agents of k types occupy distinct vertices. The agent on vertex v has utility

  u = x / (1 + d),

where d is the number of occupied neighbours of v and x is the number of those holding an agent of its own type (the agent counts itself in the neighbourhood size). An agent may jump to an empty vertex if that strictly raises its utility (its old vertex becomes empty). An equilibrium is a placement with no such jump.

They prove that equilibria always exist for k = 1 (via a potential function) and show that for k ≥ 2 there is no potential function, even for two types on a tree. In the conclusion of the arXiv version they write: "In terms of our results, the most interesting and challenging open question is whether equilibria always exist for k ≥ 2." The accepted version of the journal paper (Essex repository 30550, `modified.tcs.revision.pdf`) still states that they "were unable to show the existence of equilibria for general games" and keeps the question open.

## Result

**Theorem 1 (two types).** Let G be the 7-vertex graph made of a clique on {h, a₁, a₂, a₃} plus pendant vertices ℓ₁, ℓ₂, ℓ₃ with ℓᵢ adjacent to aᵢ. With 3 red agents and 3 blue agents (one vertex empty), no placement is an equilibrium.

**Theorem 2 (every k ≥ 2).** Let G_m consist of a hub h and vertices a₁, …, a_m forming a clique of size m + 1, plus a pendant leaf ℓᵢ on each aᵢ (2m + 1 vertices). Suppose m ≥ 3, exactly one vertex is empty, every type has 2 or 3 agents, and fewer than m types have exactly 2 agents. Then no placement is an equilibrium. In particular, for every k ≥ 2, the game on G_(k+1) with two types of 3 agents and k − 2 types of 2 agents has no equilibrium.

Theorem 1 is the case m = 3, k = 2 of Theorem 2. So the answer to the question is no, for every number of types k ≥ 2. The two-type example is balanced (3 agents of each type).

## Proof of Theorem 2

Write t(v) for the type of the agent on v. A leaf agent on ℓᵢ has utility 1/2 if aᵢ holds a friend and 0 otherwise. Suppose a placement is an equilibrium and look at the empty vertex.

**The empty vertex is a leaf ℓ_e.** Let T be the type on a_e. Any other T-agent y could jump to ℓ_e and get 1/2, so every such y must already have utility at least 1/2.
- y on a_j (j ≠ e): all m + 1 neighbours are occupied and at most 2 are friends, so u ≤ 2/(m + 2) < 1/2.
- y on a leaf ℓ_j: it needs a T-agent on a_j, which is excluded by the previous point.
- y on h: its friends among a₁, …, a_m are only a_e (previous points), so u ≤ 1/(m + 1) < 1/2.
Since T has at least 2 agents, such a y exists. Contradiction.

**The empty vertex is a_e.** The agent y on ℓ_e (type T) has utility 0. Jumping to a_e gives it a positive utility unless no T-agent sits on h or on another a_j. Then another T-agent z sits on some leaf ℓ_j with j ≠ e, and a_j is not of type T, so z has utility 0. Jumping to a_e gives z the friend y on ℓ_e, so a positive utility. Contradiction.

**The empty vertex is h.** All other vertices are occupied. Two jumps to h are available:
- (H1) If tᵢ = t(aᵢ) differs from t(ℓᵢ) and some other a_j has type tᵢ, then the agent on aᵢ has f friends among the other a's (f ≥ 1) and utility f/(m + 1). At h it would have the same f friends and m − 1 occupied neighbours, so f/m. That is an improvement.
- (H2) If t(ℓᵢ) = s differs from t(aᵢ) and some a_j has type s, the leaf agent (utility 0) gains by jumping to h.

Fix i and let T = t(aᵢ).
1. *t(ℓᵢ) = T.* Otherwise, by (H1), no other a_j has type T. Take another T-agent z. It is not on h or on any a_j, so it sits on a leaf ℓ_j with j ≠ i, and t(a_j) ≠ T. Then (H2) applies to z, because aᵢ has type T. Contradiction.
2. *No other a_j has type T.* Otherwise, by step 1 for j, the four vertices aᵢ, ℓᵢ, a_j, ℓ_j all hold T-agents, but T has at most 3.
3. *T has exactly 2 agents.* A third T-agent would sit on a leaf ℓ_j (j ≠ i) with t(a_j) ≠ T, and (H2) applies to it.

So i ↦ t(aᵢ) is injective, and each value is a type with exactly 2 agents. That gives at least m such types, contrary to the assumption. ∎

For k types on G_(k+1) with counts (3, 3, 2, …, 2), the number of agents is 2k + 2 = 2m, so exactly one of the 2m + 1 vertices is empty, and k − 2 < m types have 2 agents.

## Lean

[`lean/ModSchK.lean`](lean/ModSchK.lean) (Lean 4 with Mathlib; `#print axioms` shows only propext, Classical.choice, Quot.sound) formalises the model on G_m for an arbitrary finite set of types:
- `ModSchK.no_equilibrium`: Theorem 2 as stated above (m ≥ 3, one empty vertex, every type has 0, 2 or 3 agents, fewer than m types with exactly 2).
- `ModSchK.no_equilibrium_k`: for every k ≥ 2, any placement on G_(k+1) with counts 3, 3, 2, …, 2 is not an equilibrium.
- `ModSchK.exists_place`: such placements exist for every k ≥ 2.
- `ModSchK.connected`: G_m is connected.

Utilities are the paper's x/(1 + d) as rationals, and a jump compares the utility at the old vertex with the utility at the empty vertex after the old vertex has been vacated.

[`lean/ModSch.lean`](lean/ModSch.lean) (same axioms) is an independent check of Theorem 1: the theorem `ModSch.no_equilibrium` is proved by kernel evaluation over all placements on the 7-vertex graph.

## Computations

- Exhaustive search over connected graphs ([scripts/ne.c](scripts/ne.c)): every two-type game on at most 6 vertices has an equilibrium. The 7-vertex graph above, with 3 + 3 agents, is the only two-type game without an equilibrium on a connected 7-vertex graph. On 8 vertices there is one such graph (3 + 3), and on 9 vertices there are four (one with 3 + 3, three with 4 + 4). For three types, the smallest example has 8 vertices (counts 3, 2, 2).
- The condition on types with exactly 2 agents cannot be dropped: on G_3 with three types of 2 agents each (2 + 2 + 2), equilibria exist (6 placements).
- [scripts/chk.py](scripts/chk.py) rechecks Theorem 1 independently (all 140 placements), and [scripts/fam.py](scripts/fam.py) checks the family G_m for m ≤ 5 and all type counts.

## Earlier work searched

Searched: the arXiv and journal versions of the source; OpenAlex works citing the journal version (30 entries); later papers by the authors (DataCite); OpenAlex title and topic searches; GitHub code, issue and README searches; public AI-proof collections; preprint catalogues and DataCite. None of these settles the question. Close but different: Agarwal et al. and Elkind et al. show that equilibria can fail to exist in the standard Schelling jump game (denominator d, not 1 + d). Kanellopoulos, Kyropoulou and Voudouris' tolerance games (arXiv 2105.02699) also use the standard denominator.
