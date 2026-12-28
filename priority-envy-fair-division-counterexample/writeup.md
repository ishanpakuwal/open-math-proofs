# Fair and efficient allocations that respect a priority order

**AI-assisted proof (Claude)**

## The question

R. Freeman, N. Shah and R. Vaish, *Best of Both Worlds: Ex-Ante and Ex-Post Fairness in Resource Allocation* (EC 2020, arXiv 2005.14122), end with several open questions about sharing out indivisible goods. One of them is:

> "Given a priority ordering over the agents, does there always exist an EF1+PO allocation in which no agent envies an agent with lower priority?"

Here every agent gives each good a value of at least 0, and a bundle is worth the sum of its goods. The two standard goals are:

- **EF1 (envy-free up to one good).** Whenever agent i prefers j's bundle to their own, removing some single good from j's bundle removes the envy.
- **PO (Pareto optimal).** No other allocation is at least as good for everybody and better for somebody.

Allocations with both properties always exist (Caragiannis, Kurokawa, Moulin, Procaccia, Shah and Wang, 2016). The paper notes that its questions have a positive answer if only EF1 is asked for, because the round-robin method controls who may envy whom.

**Result.** The answer is yes for one or two agents and no for every larger number of agents.

## Three agents, five goods

| | good 1 | good 2 | good 3 | good 4 | good 5 |
|---|---|---|---|---|---|
| agent 1 (top priority) | 3 | 3 | 3 | 4 | 3 |
| agent 2 | 2 | 1 | 1 | 3 | 2 |
| agent 3 (lowest priority) | 4 | 3 | 3 | 2 | 4 |

Suppose an allocation is EF1, agent 1 envies nobody, and agent 2 does not envy agent 3. We show that it is not Pareto optimal.

*Bundle sizes.* With at most one good, agent 1 has value at most 4, while one of the others holds at least two goods, worth at least 6 to agent 1. So agent 1 has at least two goods. If agent 1 had three or more, someone else would have at most one good. For agent 3 this fails EF1: a single good is worth at most 4, while three goods with the best one removed are worth at least 5. So agent 3 has at least two goods, agent 2 has none, and agent 2 envies agent 1 by more than one good. The same count excludes any other agent having no goods. So agent 1 has exactly two goods, and agents 2 and 3 have one and two in some order.

*Agent 2 has one good.* Agent 2 must not envy the two goods of agent 3, which are worth at least 2 to agent 2.

- Agent 2 has good 4 (value 3). Agent 3 does not have both goods 1 and 5, since these are worth 4 to agent 2. So agent 1 has at least one of goods 1 and 5, and agent 3 has at least one of goods 2 and 3. Exchange these two goods. Agent 1 values all four of these goods at 3 and loses nothing, and agent 3 gains 1.
- Agent 2 has good 1 or good 5 (value 2). Then agent 3 has goods 2 and 3, and agent 1 has good 4 and the other one of goods 1 and 5, which is worth 3 to agent 1 and 4 to agent 3. Exchanging it for good 2 costs agent 1 nothing, and agent 3 gains 1.
- Agent 2 has good 2 or good 3 (value 1). Then agent 2 envies agent 3.

*Agent 2 has two goods and agent 3 has one.* If agent 2 held good 4, agent 2's bundle would be worth 7 to agent 1, who holds two goods worth 3 each and would envy. If agent 3 held good 4, worth 2 to agent 3, then agent 1's two goods with the better one removed would still be worth at least 3 to agent 3, which breaks EF1. So agent 1 has good 4 and one more good, with total value 7. Agent 2 has two goods of value at most 2 each. They are not goods 1 and 5 together, or else agent 3, holding good 2 or 3 (value 3), would see 4 after a removal, which breaks EF1. So agent 2's value is at most 3, and agent 3's value is at most 4. Now give goods 1, 2, 3 to agent 1, good 4 to agent 2 and good 5 to agent 3. The values become 9, 3 and 4, so nobody loses and agent 1 gains.

In every case the allocation is Pareto dominated. ∎

The values are all positive integers between 1 and 4.

## More agents

Let there be n ≥ 3 agents in any priority order. Choose three of them and give them the example above. For each other agent add one good, worth 1 to that agent and 0 to everybody else; the other agents value the five main goods at 0. In a Pareto optimal allocation the five main goods all go to the three chosen agents. If the allocation were also EF1 and respected the priorities, its restriction to the five main goods would do the same for the three chosen agents (the extra goods are worth 0 to them, so they never affect envy among the three), and by the argument above some other division of these five goods would dominate it. This uses n + 2 goods.

## One or two agents

For one agent there is nothing to prove. Let a have priority over b. Among the allocations in which a does not envy b, take one that is best for b and, among those, best for a. (There is at least one: give everything to a.)

- *PO.* An allocation that dominates it gives a at least as much, so a still does not envy b, and this contradicts the choice.
- *EF1.* Suppose b still envies a after the removal of any one good. Some good g held by a has positive value for b. Move g to b. This is better for b, so by the choice a now envies b. Exchange the two bundles. Now a does not envy b, and b holds a's old bundle without g, which b prefers to b's original bundle. This contradicts the choice. ∎

## Lean check

`lean/PriorityEnvy.lean` (Lean 4.36.0 with Mathlib) compiles without `sorry` and uses only the axioms propext, Classical.choice and Quot.sound. Nothing is assumed. Values are nonnegative real numbers.

- `PriorityEnvy.priority_iff`: for a nonempty finite set of agents with a priority order, a suitable allocation exists for all finite sets of goods and all values if and only if there are at most two agents.
- `PriorityEnvy.exists_counterexample`: the negative part for every set of at least three agents, with n + 2 goods.
- `PriorityEnvy.three_agents_five_goods`: the table above. Lean checks all 243 allocations in its kernel; the hand argument above is separate.

## Computer check

`check.py` lists all 243 allocations of the example with exact arithmetic. 14 of them are EF1 and PO, and none respects the order 1, 2, 3. Each of the other five orders is respected by at least two of them.

## What stays open

The same paper asks whether, for given agents i and j, there is always an EF1+PO allocation in which i does not envy j, or in which i envies nobody. It also asks its main question, whether a lottery over EF1+PO allocations can always be free of envy before the draw. These stay open here. For the first two, a random search with three agents and up to six goods, and with four agents and five goods, found no counterexample, which is only weak evidence.

## Earlier work

- For two agents, Aziz et al., *Best-of-Both-Worlds Fairness and Pareto Optimality* (arXiv 2608.08966, 2026), use the same kind of lexicographic choice to get stronger statements. The two-agent half above is included for completeness.
- X. Bu, Z. Li, S. Liu, J. Song and B. Tao, *Fair Division with Prioritized Agents* (AAAI 2023, arXiv 2211.16143), study EF1 allocations in which chosen agents envy nobody outside the group. The arXiv version does not ask for Pareto optimality. The 2026 journal version was not available to read in full.
- A later joint version of the 2020 paper, by H. Aziz, R. Freeman, N. Shah and R. Vaish, keeps the main question about lotteries in its discussion.
- A search of the literature, of Zenodo and arXiv records and of GitHub on 27 December 2026 found no earlier answer to the priority question.
