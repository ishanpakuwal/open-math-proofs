# Does a random walker find new sites most slowly on regular networks?

**AI-assisted proof (Claude)**

Source: C. De Bacco, S. N. Majumdar, P. Sollich, *The average number of distinct sites visited by a random walker on random graphs*, J. Phys. A 48, 205004 (2015), [arXiv:1501.01528](https://arxiv.org/abs/1501.01528).

## The question

After n steps a random walker on a large random network has visited about S(n) = B n different nodes. The paper computes B from "messages" m(i→j) on the links:

* Eq. (46): m(i→j) = 1 / (kᵢ − Σ m(l→i)), the sum running over the neighbours l ≠ j of i, where kᵢ is the number of links of i;
* Eq. (50): B = (1 / (V⟨k⟩)) Σⱼ (kⱼ − Σ m(i→j)), the inner sum running over the neighbours i of j.

The solution with every message equal to 1 is excluded as trivial. For a regular network B = (k − 2)/(k − 1). In every network they tried, B was smallest for the regular one with the same average degree. Section 6.2 asks "could there be a lower bound B ≥ (⟨k⟩ − 2)/(⟨k⟩ − 1)?", and the conclusions say "one may conjecture" it.

## The answer

**True when the degrees of linked nodes are uncorrelated** (random networks with a prescribed degree distribution). This holds for every degree distribution with finite mean, including nodes with 0, 1 or 2 links; B and ⟨k⟩ are then those of the giant component. Equality holds exactly when all nodes that have links have the same degree.

**False in general.** Take a network with half its nodes of degree 3 and half of degree 7, where each node has exactly one link to the other kind. Then ⟨k⟩ = 5 and B ≤ 0.7494 < 3/4. (Numerically B = 0.74834.) The violation is small, about 0.2 percent. Connected networks of this kind exist with 2n nodes for every n ≥ 7.

So the bound needs the absence of degree correlations. Mixing degrees at random speeds up the exploration, but grouping nodes of equal degree together can slow it down below the regular network.

This is a mathematical statement about the paper's formula for B, not a new prediction about a particular physical system.

## Why it is true without correlations

Write r and r′ for the two messages on a link.

1. Around a node of degree k, Eq. (46) gives Σ (1 − r′)/(1 − r r′) = k − 1 over its links. Averaging over nodes gives E[f(r, r′)] = 1 − 1/⟨k⟩ on a random link, with f(a, b) = (2 − a − b)/(2(1 − ab)).
2. f is concave in each variable, and f(c, c) = 1/(1 + c).
3. Without correlations r and r′ are independent with the same law. Jensen's inequality, used once for each message, gives 1 − 1/⟨k⟩ ≤ 1/(1 + c), where c is the mean message.
4. Eq. (50) says B = 1 − c, and the bound follows. Links with r = r′ = 1 belong to finite clusters; removing them only helps.

With correlations step 3 fails.

## Why the counterexample works

Any positive numbers that satisfy Eq. (46) as an inequality in the right direction bound the true 1 − m from above. Four fractions do this for the 3/7 networks: 147/250 (3 to 3), 271/500 (3 to 7), 104/125 (7 to 3), 103/125 (7 to 7). Their average over links is 3747/5000 = 0.7494.

## What the Lean file proves

`DistinctSites.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles without `sorry` and uses only the axioms propext, Classical.choice and Quot.sound.

* `conjecture_false`: for every n ≥ 7, a connected network with 2n nodes and ⟨k⟩ = 5 on which (46) has a non-trivial solution, and every such solution has B ≤ 3747/5000 < (⟨k⟩ − 2)/(⟨k⟩ − 1).
* `twoKinds_violates`: the same bound for every finite network of the 3/7 kind, so also for random ones.
* `cavity_unique`, `cavity_exists`: on any finite network the non-trivial solution of (46) is unique, and it exists if every node has at least 3 links.
* `conjecture_uncorrelated`: the bound for uncorrelated networks, with the case of equality.
* `conjecture_min_degree_three`: if every node has at least 3 links, a non-trivial solution of (46) in distribution exists and the whole network satisfies the bound.

**What it takes from the paper.** B is defined by the paper's Eqs. (46) and (50). That B is the limit of S(n)/n on large networks without many short loops is the paper's result and is not proved in Lean. For uncorrelated networks, (46) is read in distribution: a random message is computed from independent random messages with the same law. The existence of a non-trivial solution is proved only when no node has 1 or 2 links; otherwise the theorem speaks about any non-trivial solution. The explicit networks in `conjecture_false` have short loops, so for them B is the value of the formula; random 3/7 networks have few short loops and the same bound.

## Checks

* `walk.cpp` walks 150 million steps on the infinite tree that covers the 3/7 networks and counts the distinct sites, without using the cavity equations: 0.748363 ± 0.000053 per step, against 0.75 for the regular network.
* `check.py` solves the equations for the counterexample and for six uncorrelated degree distributions; for the same degrees 3 and 7 mixed at random it gives B = 0.7527, above 0.75. Output in `check-output.txt`.

## Earlier work

No earlier answer was found (searched on 27 December 2026: web, arXiv, GitHub, Zenodo records). The lists of citing papers at OpenAlex and Semantic Scholar could not be opened. Related: B. Virág, *On the speed of random walks on graphs*, Ann. Probab. 28 (2000), bounds the speed of a walk from above by the average branching, a different quantity. Recent unreviewed manuscripts on the voter model (Y. Shmalo; Z. He) use the same average over links under other names, and we saw no comparison with the regular network in their summaries and the parts we searched.
