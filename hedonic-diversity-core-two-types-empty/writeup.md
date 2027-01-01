# Two types of single-peaked preferences do not guarantee a non-empty core in hedonic diversity games

**AI-assisted proof (Claude)**

## The question

Bredereck, Elkind and Igarashi, *Hedonic Diversity Games* (AAMAS 2019; arXiv 1903.00303, Section 3), study coalition formation with red and blue agents. Each agent ranks coalitions only by their red ratio θ_R(S) = |S ∩ R| / |S|, through a linear order over Θ = { r/s : 0 ≤ r ≤ |R|, 1 ≤ s ≤ |R| + |B| }. A coalition S blocks a partition π if every agent of S strictly prefers S to its own coalition, and π is core stable if nothing blocks it.

Their Example 3.1 has single-peaked preferences of three kinds and an empty core. Their Proposition 3.5 shows that the core is non-empty when all agents have the same preferences. Right after it they write:

> "We conjecture that with only two types of single-peaked preferences, the core is non-empty as well."

## Result

**Theorem.** The conjecture is false. Some hedonic diversity game with 10 agents (8 red, 2 blue), in which every agent has one of two single-peaked orders, has no core stable partition.

**The game.** Red agents are x1, …, x5 and z1, z2, z3. Blue agents are b1 and b2. Here Θ uses r ≤ 8 and s ≤ 10. Above 3/4 its elements are 7/9 < 4/5 < 5/6 < 6/7 < 7/8 < 8/9 < 1, with nothing else between 3/4 and 1.

- **Type A** (x1, …, x5, b1, b2): 7/8 ≻ 6/7 ≻ 5/6 ≻ 8/9 ≻ 4/5 ≻ 1 ≻ (all remaining ratios, larger before smaller).
- **Type B** (z1, z2, z3): 4/5 ≻ 5/6 ≻ 6/7 ≻ 7/9 ≻ 3/4 ≻ 7/8 ≻ (all ratios below 3/4, larger before smaller) ≻ 8/9 ≻ 1.

Both orders are single-peaked, with peaks 7/8 and 4/5: each new entry is the next ratio of Θ to the left or to the right of those already listed. All agents of a type have literally the same order. Example 3.1 is looser than this: there the blue agents' orders match their category's only on ratios they can reach.

**Proof.** Suppose π is core stable. Then π is individually rational, since otherwise a singleton blocks. So every x sits in a coalition with ratio in {7/8, 6/7, 5/6, 8/9, 4/5, 1}. A coalition that holds an x and a blue agent therefore has either one blue agent and r reds with 4 ≤ r ≤ 8 (ratio r/(r+1)), or both blue agents and all 8 reds (ratio 4/5). Write X = {x1, …, x5} and Z = {z1, z2, z3}.

1. **Some coalition holds both blue agents and an x.** Then π is the grand coalition, with ratio 4/5. The coalition X ∪ {b1} has ratio 5/6, and every member prefers 5/6 to 4/5, so it blocks.
2. **No x shares a coalition with a blue agent.** Then every x has ratio 1, and each blue agent's coalition holds at most the three z's, so its ratio is at most 3/4. X ∪ {b1} (ratio 5/6) blocks.
3. **Some coalition M holds an x, exactly one blue agent b and r reds.** Let b′ be the other blue agent.
   - r = 8 (ratio 8/9): b′ is alone. X ∪ {b′} (ratio 5/6) blocks.
   - r = 7 (ratio 7/8): only one red is outside M, so b′'s ratio is 0 or 1/2. {b′} ∪ Z (ratio 3/4) blocks. The z's in M prefer 3/4 to 7/8, a z outside M has ratio 1/2 or 1, and b′ prefers 3/4 to 0 and to 1/2.
   - r = 6 (ratio 6/7): b′'s coalition has at most two reds, so its ratio is at most 2/3. By individual rationality every x outside M has ratio 1. If at most one z is in M, then X ∪ {b} plus two z's from outside M (ratio 7/8) blocks: under B, 7/8 beats every ratio below 3/4 and beats 1. If at least two z's are in M, some x is outside M, and {x, b′} ∪ Z (ratio 4/5, the peak of B) blocks.
   - r = 5 (ratio 5/6): b′'s coalition has at most three reds, so its ratio is at most 3/4, and every x outside M has ratio 1. If some z is outside M, then X ∪ {b, z} (ratio 6/7) blocks. Otherwise M = {b, two x's} ∪ Z and b′ is alone, so {x, b′} ∪ Z (ratio 4/5) blocks, taking an x outside M.
   - r = 4 (ratio 4/5): every x has ratio 4/5 or 1. X ∪ {b} (ratio 5/6) blocks.

The cases cover every partition, so the core is empty. ∎

**How it was found.** A hill-climbing search over pairs of single-peaked orders, with an exhaustive core check of every partition, found several such games with 10 agents (scripts/hc.c). Among them are games where both types contain red and blue agents, such as 5+1 and 3+1. The search found none with 9 or fewer agents in about 5,000 runs, but that search was not exhaustive. 20,000 purely random games with up to 11 agents all had a non-empty core, so these games are rare. The game was checked with three separate programs (scripts/core2.py, scripts/hc.c, scripts/genc.py), and scripts/core2.py also reproduces the empty core of the paper's Example 3.1.

**Narrower reading.** If "two types" is read as "all red agents share one order and all blue agents share another", this example does not apply, since red agents appear in both types. That reading is still open. The same search restricted to it (about 36,000 hill-climbing runs with up to 16 agents, scripts/hcol.c) found no game with an empty core.

## Lean

`HDG.lean` (Lean 4 with Mathlib) checks the theorem from the definitions, at the level of agents and partitions:

- `HDG.core_empty : ∀ P : Partition, ¬ CoreStable P`. A partition gives each agent i a coalition C i with i ∈ C i, and j ∈ C i implies C j = C i. A blocking coalition is non-empty, and each member strictly prefers it. Preferences compare red ratios through `rankA` and `rankB`.
- `rank_ratio`, `rank_injective`, `singlePeaked_A` and `singlePeaked_B` show that the two rank functions depend only on the ratio r/s, are injective on Θ (so they define linear orders), and are single-peaked with peaks 7/8 and 4/5.
- The proof records, for each agent, whether it shares b1's coalition, b2's coalition, or neither. This works because a coalition without a blue agent has ratio 1, whatever its size. A kernel `decide` then shows that each of the 13,122 resulting assignments is blocked by one of 24 explicit coalitions (the cases above, plus singletons).

Only the standard axioms are used (`propext`, `Classical.choice`, `Quot.sound`); there is no `native_decide`. The file has 284 lines.

## Earlier claims

The following searches found no earlier answer to this conjecture: OpenAlex citers of the paper (47), its arXiv versions (only v1), and web searches. GitHub code, issue and README searches, including the isitsolved/journal, kolinhuang0427, 6/clank-lab, alvinhhh, 12fn, MathNotSlop, Toolblox and 10m-u catalogues, also found nothing, as did DataCite. 6/clank-lab settles a different question from Brandt, Bullinger and Wilczynski (IS dynamics in symmetric fractional hedonic games). The AAMAS proceedings text was not readable from here.
