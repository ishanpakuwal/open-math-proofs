# The "gaps within 1" strengthening of the chairman-assignment theorem fails

**AI-assisted proof (Claude)**

Finite exact computation, two independent programs, and a complete Lean proof.

**Source.** O. Angel, A. E. Holroyd, J. B. Martin, J. Propp, "Discrete low-discrepancy sequences", arXiv 0910.1077 (v3, July 2010), last section. They restate their theorem: for any probability vector π there is a partition of ℕ = {1,2,…} into sets F_i of density π(i) with |F_i ∩ {1,…,k}| − π(i)k ∈ [−1,1] for all k. Then they write: "An even stronger condition we might seek is that the gap between the mth and nth elements of F_i (for all i and all n ≥ m ≥ 1) is within 1 of (n−m)/π(i). If 'within 1' is interpreted in the strict sense ... this condition cannot always be achieved; e.g., with π = (1/2, 1/3, 1/6) ... However, if 'within 1' is interpreted in the weak sense (i.e., the difference is less than or equal to 1), then we do not know of a counterexample."

**Credit: the answer already follows from Liu and Reis.** S. Liu and V. Reis (arXiv 2511.18546, ITCS 2026, Proposition 5) show by computer (a Gurobi solve) that for π = (0.01, 0.48, 0.51) no assignment of 100 consecutive slots keeps the count discrepancy at most 1 on every interval; the best possible is 1.32. They do not mention the gap condition, but it implies that interval condition. Take a partition satisfying the weak gap condition, and a window (x, y] with x at least the first element of every class. Let F_i have c elements f_m, …, f_n in the window.
- Upper bound: f_m ≥ x + 1 and f_n ≤ y, so (c − 1)/π(i) − 1 ≤ f_n − f_m ≤ y − x − 1, which gives c ≤ π(i)(y − x) + 1.
- Lower bound: f_{m−1} ≤ x and f_{n+1} ≥ y + 1, so y − x + 1 ≤ f_{n+1} − f_{m−1} ≤ (c + 1)/π(i) + 1, which gives c ≥ π(i)(y − x) − 1. The case c = 0 is the same argument with consecutive elements f_m ≤ x < y < f_{m+1}.

Restricting such a partition to 100 consecutive positions past all first elements would contradict their Proposition 5. So their result already answers the question in the negative. What we add is a small explicit counterexample, (2/11, 4/11, 5/11), proved in Lean, and the exact finite-state classification below (all vectors with denominator at most 10 admit such partitions; a list of failures with denominators 11 to 16).

**Result.** There is a counterexample: π = (2/11, 4/11, 5/11). No partition of ℕ into infinite sets F_1, F_2, F_3 satisfies |(f_n − f_m) − (n−m)/π(i)| ≤ 1 for all i and n ≥ m. Here f_1 < f_2 < … are the elements of F_i. This holds even before densities are mentioned: we only use that each F_i is infinite. In fact no colouring of {1,…,11} meets the conditions that such a partition forces.

Other counterexamples:
- Every vector (a,b,c)/11 with distinct a,b,c fails: (1,2,8), (1,3,7), (1,4,6), (2,3,6), (2,4,5).
- So do (3,4,6)/13 and many more 3-, 4- and 5-part vectors with denominators 11 to 16, for example (1,1,4,5)/11 and (1,1,1,4,6)/13.
- Every 3-, 4- and 5-part vector with denominator at most 10 does have such a partition (exact finite-state search, with explicit periodic solutions).
- The strict-sense example (1/2, 1/3, 1/6) has one in the weak sense, for example F_1 = {1,2,4,6,8,…}, F_2 = {3,5,9,11,15,17,…}, F_3 = {7,13,19,…}.

**Why a finite check suffices.** Write g_n = f_n − n/π(i). The condition for F_i says exactly that all g_n lie in one closed interval of length 1. Take a partition of ℕ that works and look at its restriction to {1,…,T}. In it:
- (a) the points of each class (re-indexed from 1) still have max g − min g ≤ 1;
- (b) once a class has appeared, its next element comes no later than (n+1)/π(i) + min g + 1, because that element exists.

[scripts/win.py](scripts/win.py) searches every colouring of {1,…,T} under (a) and (b), and lets a class start late or not at all. For (2,4,5)/11 it finds none with T = 11, so no partition exists. [scripts/gap.py](scripts/gap.py) is a separate exact program. It builds the finite automaton of all reachable constraint states and asks whether an infinite path exists in which every class appears. It agrees on every vector tested (385 vectors, denominators up to 16, up to 5 parts).

**Lean.** [lean/GapCounterexample.lean](lean/GapCounterexample.lean) (one file, `import Mathlib`; 169 lines). Complete: no sorry, no native_decide or bv_decide; `#print axioms` gives only propext, Classical.choice, Quot.sound. Theorem `GapLD.no_gap_partition`: there is no f : Fin 3 → ℕ → ℕ with each f i strictly increasing, every positive integer equal to f i n for exactly one pair (i, n), all values positive, and |(f i n − f i m) − (n − m)/π(i)| ≤ 1 for all i and m ≤ n, where π = (2/11, 4/11, 5/11). The sets F_i are the ranges of f i, so they are infinite and partition the positive integers. Proof: a valid partition colours {1,…,11} so that any two positions x < y of colour i, with k positions of colour i in (x, y], satisfy |a_i(y − x) − 11k| ≤ a_i, where (a_i) = (2, 4, 5). A pruned search over colourings, checked by `decide +kernel`, shows that no colouring of {1,…,11} does this. This uses only condition (a); the deadline condition (b) is not needed for this vector.

**Related work.**
- S. Liu and V. Reis, "Weighted Chairman Assignment and Flow-Time Scheduling" (arXiv 2511.18546, ITCS 2026), Proposition 5, disproves the interval-count form (discrepancy at most 1 on every interval), with π = (0.01, 0.48, 0.51) and n = 100, by a Gurobi computation. As explained under "Credit" above, that already implies a counterexample to the weak gap condition.
- RyuKaSa/LD0_almost_webster_partitions (GitHub, Dec 2026) answers X. Li's question on staying within distance 1 of fixed Webster positions. That is a strip of width 2 around a fixed line, which is a different condition again.
- The phenomenon resembles Fraenkel's conjecture on exact covers by Beatty sequences (distinct densities): here too only vectors with distinct parts failed among 3-part vectors.

**Earlier claims searched (31 Dec 2026):** OpenAlex title and citers of 0910.1077 (5 citers; the ITCS 2026 paper is the only one on this topic). GitHub issues, READMEs and code for the arXiv id and "chairman assignment". The code hit RyuKaSa/LD0_almost_webster_partitions is read above and is a different problem.
