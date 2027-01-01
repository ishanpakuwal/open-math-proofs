# Weighted-median opinion dynamics with different prejudices need not converge

**AI-assisted proof (Claude)**

## The question

Zhang, Liu, Chen and Mei, *Convergence Analysis of Weighted-Median Opinion Dynamics with Prejudice* (arXiv 2408.01899, 2024; IEEE Trans. Automat. Control 70(6):4155–4162, 2025), study the synchronous dynamics (all agents update at once)

x_i(t+1) = λ_i u_i + (1 − λ_i) Med_i(x(t); W),

where W is row-stochastic, Med_i is a weighted median of x(t) with the weights of row i (their Definition 2.1; ties broken towards x_i), agent i is *prejudiced* if λ_i ∈ (0,1] and *unprejudiced* if λ_i = 0. In Section 4 they assume that all prejudices are equal (system (15)) and prove (Theorem 4.1) that the opinions converge, and reach consensus exactly when no cohesive set (Definition 4.1: a nonempty M with Σ_{j∈M} w_ij ≥ 1/2 for every i ∈ M) consists of unprejudiced agents only. Their conclusion says:

> "However, if they have different prejudices the convergence of system (15) is still unknown."

## The answer

For the synchronous system the answer is negative in general. Convergence can fail, even when no cohesive set consists of unprejudiced agents only and every agent gives positive weight to its own opinion, for every choice of susceptibilities and every tie-breaking rule.

**Example.** Four agents. Agents 0 and 1 are prejudiced with u_0 = 0, u_1 = 1 and arbitrary λ_0, λ_1 ∈ (0,1]; they listen only to themselves (w_00 = w_11 = 1). Agents 2 and 3 are unprejudiced, with rows

- w_2 = (3/10, 3/10, 1/10, 3/10),
- w_3 = (3/10, 3/10, 3/10, 1/10).

Start from x(0) = (0, 1, 0, 1). Then x(t) = (0, 1, 0, 1) for even t and (0, 1, 1, 0) for odd t, forever.

**Proof.** Agents 0 and 1 see only themselves, so their median is their own opinion and x_0 = 0 = u_0, x_1 = 1 = u_1 stay fixed. In state (0,1,0,1), agent 2 puts weight w_20 + w_22 = 2/5 on opinion 0 and w_21 + w_23 = 3/5 on opinion 1: the value 0 fails Definition 2.1, because weight 3/5 > 1/2 lies above it, so the unique weighted median is 1. Agent 3 puts weight w_30 + w_32 = 3/5 on 0 and 2/5 on 1, so its unique weighted median is 0. The state becomes (0,1,1,0). There agent 2 puts w_20 + w_23 = 3/5 on 0 (median 0) and agent 3 puts w_31 + w_32 = 3/5 on 1 (median 1), so the state returns to (0,1,0,1). All medians are unique, so the tie rule plays no role. Agent 2's opinion alternates 0, 1, 0, 1, … and has no limit.

**No unprejudiced cohesive set.** The unprejudiced agents are 2 and 3. For M = {2}: w_22 = 1/10; M = {3}: w_33 = 1/10; M = {2,3}: w_22 + w_23 = 2/5 < 1/2. So the condition of Theorem 4.1 holds, and with equal prejudices the same network would converge to consensus.

**A symmetric example.** Symmetry of W does not help either. Take the complete network where every agent gives weight 1/5 to itself and 4/15 to each of the others (W symmetric and doubly stochastic, every entry positive). Agent 0 is prejudiced with λ_0 = 1/4, u_0 = 6; agent 1 with λ_1 = 1/2, u_1 = 2; agents 2 and 3 are unprejudiced. From (15/4, 11/4, 3, 7/2) the state alternates with (15/4, 11/4, 7/2, 3) forever. In the first state the unique weighted medians seen by agents 0 to 3 are 3, 7/2, 7/2, 3; in the second they are 3, 7/2, 3, 7/2 (with four distinct opinions, each of weight 1/5 or 4/15, the median is the value where the cumulative weight first passes 1/2). For example agent 0 gets (1/4)·6 + (3/4)·3 = 15/4 and agent 1 gets (1/2)·2 + (1/2)·(7/2) = 11/4. No cohesive set of unprejudiced agents exists: {2} and {3} have 1/5, and {2,3} has 1/5 + 4/15 = 7/15 < 1/2.

The same behaviour appears with prejudiced agents that also listen to others: random search (exact rational arithmetic, the paper's tie rule) finds many period-2 cycles with 4 agents and λ values such as 1/2 and 3/4, under the paper's cohesive-set condition. With all prejudices equal, the same search (30,000 random systems) found no cycle, as their Theorem 4.1 says; with 3 agents no cycle was found.

## Lean

`WMed.lean` (Lean 4 + Mathlib, standard axioms only) models the update with ANY weighted median in the sense of Definition 2.1 at every step, and proves:

- `WMed.W_nonneg`, `WMed.W_rowsum`, `WMed.W_diag_pos`: W is row-stochastic with positive diagonal;
- `WMed.no_unprejudiced_cohesive`: every nonempty M ⊆ {2,3} has an agent i ∈ M with Σ_{j∈M} w_ij < 1/2;
- `WMed.alternates`: for every λ_0, λ_1 and every trajectory from (0,1,0,1), x(t) alternates between (0,1,0,1) and (0,1,1,0);
- `WMed.traj_exists`: such a trajectory exists;
- `WMed.not_convergent`: agent 2's opinion does not converge;
- symmetric example: `WMed.W2_symm`, `W2_pos`, `W2_rowsum`, `W2_no_unprejudiced_cohesive`, `alternates2`, `traj2_exists`, `not_convergent2`.

## A condition that does give convergence (by hand)

**Proposition.** If every unprejudiced agent i has w_ii ≥ 1/2, then with the paper's tie rule (the weighted median closest to x_i) the system converges for any prejudices u and any λ_i ∈ (0,1] of the prejudiced agents.

*Proof.* If w_ii ≥ 1/2, the weight on opinions strictly below x_i, and the weight strictly above, are each at most 1 − w_ii ≤ 1/2, so x_i is itself a weighted median and the tie rule returns Med_i = x_i. Each unprejudiced agent therefore keeps its initial opinion forever, which is exactly the update of a prejudiced agent with λ_i = 1 and u_i = x_i(0). The whole system then is a system of prejudiced agents only, and their Theorem 3.1 gives convergence (at rate (1 − λ_min)^t). ∎

This rests on the authors' Theorem 3.1 and is not in Lean. It is mild: such agents never move, and each of them is on its own a cohesive set, so this case lies outside the condition of Theorem 4.1. Random search with these self-weights (20,000 systems, different prejudices) found no cycle. A condition that guarantees convergence with different prejudices while allowing all unprejudiced agents to move stays open; the two examples show that neither the cohesive-set condition, nor positive self-weights, nor a symmetric doubly stochastic W is enough.

## How it was found and earlier claims

Found by a random search over small systems. We found no earlier claim: OpenAlex title search and the citing works of both versions (including arXiv 2601.06515, 2610.16406, 2611.24449, 2404.16318, 2406.17552, whose texts were searched), GitHub code, issue and README searches, the usual collections of AI-written results, Z. He's catalogue and DataCite. Without prejudice, synchronous weighted-median dynamics were already known to be able to enter oscillatory cycles (Wu, Wang, Hu, ISAICS 2025, "Convergence Analysis and Extensions for the Weighted-Median Opinion Dynamics under Synchronous Updates"; we read only its abstract); what is new here is that oscillation survives the authors' cohesive-set condition once prejudices differ. We have not read the published IEEE version (arXiv has only v1) or the authors' follow-up in Sci. China Inf. Sci. (2025) on the minimum number of prejudiced agents.

## Remark

The example is small and the mechanism is simple: two agents with fixed, different prejudices feed two followers, each of which copies the opinion held by the majority of its weight, and the followers' own mutual influence makes them swap. The point is that the paper's cohesive-set condition, which guarantees convergence for equal prejudices, does not guarantee it once prejudices differ. Positive self-weights and symmetry do not help either, as the examples show.
