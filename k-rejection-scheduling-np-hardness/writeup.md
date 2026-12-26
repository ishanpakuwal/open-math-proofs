# Scheduling with exactly k rejections and weight-proportional rejection cost is weakly NP-hard

AI-assisted proof (Claude)

**Source.** Guangjing Yang, *Solutions to sequencing and bargaining games*, PhD thesis, University of Twente, 2021 (doi 10.3990/1.9789036551298), Section 3.6, Definition 3.5 and Conjecture 3.1. Conjecture 3.1 says two problems are weakly NP-hard: the "0-1 learning function" problem and the "k-rejection" problem. The thesis says neither proof is known. This note settles the **k-rejection half**. The 0-1 learning half is still open (see the end).

Catalog entry: 10m-u/open-problems-catalog Q3816 (status "open", literature check 10 October 2026).

## The problem

Jobs N = {1,…,n} have positive integer processing times p_j and nonnegative integer weights w_j. Integers k ∈ {0,…,n} and e ≥ 0 are also part of the input. Choose the set S of scheduled jobs with |N∖S| = k, so exactly k jobs are rejected. Schedule S on one machine starting at time 0. Rejecting job j costs e·w_j. Minimize

  F(S) = W(S) + e·w(N∖S),  where W(S) = min Σ_{j∈S} w_j C_j.

By Smith's rule, W(S) is attained by ordering S by nondecreasing p_j/w_j.

**Theorem.** The decision version ("is min F ≤ K?") is NP-hard, and the problem can be solved in pseudo-polynomial time. So it is weakly NP-hard, as conjectured.

*Pseudo-polynomial algorithm.* Sort all jobs by Smith's ratio. Scan them in that order, keeping the number of jobs scheduled so far and their total processing time t. Scheduling job j adds w_j(t+p_j), and rejecting it adds e·w_j. This takes O(n²·p(N)) time.

## Reduction from Partition

Take a Partition instance: positive integers a_1,…,a_s with Σa_i = 2B. Without loss of generality s ≥ 2. Set

- H = 64·max(B,s)², μ = H⁻⁶, ν = H⁻²⁰;
- q_i = i(2s+2−i)/2, w_i = 1+μHq_i, p_i = 1+μ(Hq_i+i) for i = 1,…,s;
- e₀ = s+1+1/H, e = e₀+νB;
- P_i = Σ_{l≤i} p_l, G_i = Σ_{l≥i} w_l, ρ_i = (e₀−P_i)/G_i, κ_i = a_i²/(2G_i).

Each index i gives two jobs:

- a *zero job* z_i = (p_i, w_i);
- a *one job* o_i = (p_i + νρ_i a_i − ν²κ_i, w_i + νa_i).

So n = 2s, and we set k = s. For T ⊆ [s], let F(T) be the cost of scheduling o_i for i ∈ T and z_i for i ∉ T. Set the threshold to K = F(∅) − ν²(B²/2 − 1/4).

All numbers are rationals with polynomially many bits. Multiplying every processing time and e by one common denominator, and every weight by another, scales every cost and K by the same factor. This gives an integer instance in polynomial time.

**Claim.** min F ≤ K if and only if some subset of the a_i sums to B.

### Step 1: exact expansion

Write each job as (1+x_j, 1+y_j). Let S be scheduled with |S| = s, listed in Smith order, and say the r-th scheduled job has index j_r. Then, exactly,

F(S) = s(s+1)/2 + e·s + e·Y + Σ_r [(r−e)·y_(r) + (s+1−r)·x_(r)] + Σ_{t≤r} y_(r)x_(t),

where Y = Σ_{all jobs} y_j does not depend on S.

*Smith order.* For both jobs of index i, p/w = 1 + μi + O(μ²Hs³) + O(νB), so scheduled jobs run in index order.

*The μ-level terms.* Put in x = μ(Hq_j + j) and y = μHq_j, the parts shared by both jobs of an index. Use s+1−e = −1/H − νB. The bracket becomes

μ Σ_r [−q_{j_r} + j_r(s+1−r)] − μHνB·Σ_r q_{j_r} = (μ/2)·Σ_r (j_r − r)² − (μ/2)·Σ_r r² − μHνB·Σ_r q_{j_r}.

*Size of the rest.* Every |x_j|, |y_j| ≤ 3μHs². So the quadratic sum is at most 9μ²H²s⁶ ≤ μ/64. The ν-parts of the linear bracket are at most 30νBs. The term μHνBΣq is at most 2μHνBs³. Both of these are far below μ/64.

### Step 2: you must pick exactly one job from each index

If the multiset {j_r} is not {1,…,s}, then Σ(j_r−r)² ≥ 1. So F(S) ≥ F(∅) + μ/2 − μ/8 > F(∅) ≥ K + ν²/4.

Hence a solution can be ≤ K only if it schedules exactly one job of each index. Those are exactly the selections F(T).

### Step 3: exact formula for F(T)

With one job per index, the order is 1,…,s. Let X = Σ_{i∈T} a_i. Expanding directly gives the exact identity

F(T) − F(∅) = ν²·[ −BX − ½Σ_{i∈T} a_i² + Σ_{l≤i; l,i∈T} ρ_l a_l a_i ] − ν³·Σ_{l≤i; l,i∈T} κ_l a_i.

The terms linear in ν cancel by the choice of ρ_i, and the −ν²κ_i correction cancels the diagonal. Write ρ_l = 1+ε_l. Then e₀−P_l = s+1−l+1/H−O(μHs³) and G_l = s+1−l+O(μHs³), so |ε_l| ≤ 2/H. Since Σ_{l≤i} a_l a_i = ½(X² + Σa_i²),

F(T) − F(∅) = ν²·[ ½(X−B)² − B²/2 + E ],  with |E| ≤ (2/H)·4B² + O(νsB³) < 1/8 + 10⁻⁹.

So F(T) ≤ K if and only if ½(X−B)² + E ≤ 1/4. If X = B, this holds. If X ≠ B, then ½(X−B)² ≥ ½ and it fails. This proves the claim and the theorem. ∎

## Checks

`check.py` uses exact rational arithmetic.

- It builds the instance for 40 Partition instances (11 hand-picked and 29 random, with 2 to 6 numbers). For each one, it tries all C(2s,s) ways to reject s jobs. In every case, min F ≤ K exactly when a partition exists (21 yes, 19 no). The optimum always takes one job per index.
- It also confirms the Step 3 identity exactly for every T, on 5 instances.

Output: `check_output.txt`.

## What this does and does not settle

- **Proved:** the k-rejection problem of Definition 3.5 is weakly NP-hard. This uses common rejection cost e·w_j, exactly k rejections, and k and e as part of the input.
- **Not covered:** the other half of Conjecture 3.1, the "0-1 learning function" problem. There, the cost is W(S) + p(S)·w(N∖S) with |S| = k, so the rejection rate is p(S) and is not a free input. The same idea does not carry over directly, because the cross terms no longer collapse to a multiple of X². Conjecture 3.2 (general learning functions) is also not covered.
- **Lean.** The reduction, the size bounds and the dynamic program are proved in Lean; see the last section.
- **Earlier work:** Mnich and Wiese (arXiv 1311.4021) prove W[1]-hardness for at most k rejections with general job-specific costs e_j. Engels et al. prove weak NP-hardness for general e_j with no limit on the number of rejections. Neither covers costs proportional to weight with exactly k rejections, which is why Yang states it as a conjecture. No later answer was found on Google search, GitHub code search (including the AI proof repositories sparklesviii23/solved-conjectures, 1337isnot1337/solved-conjectures, the-omega-institute/trureturing, aadrianvv/kiwi-math-slopdrop and lefttosolve2/open-math-agents) or Zenodo, on 26 December 2026.

## Lean check

File: [KRejection.lean](KRejection.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean KRejection.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** the reduction and what makes it valid. `reduction` says that the explicit instance has a schedule within the threshold exactly when the Partition instance has a solution. `pp_pos` and `numbers_small` say that the processing times are positive and that every number has polynomially many digits. `dp_correct` says that the dynamic program returns the least cost.
- **Assumed:** nothing beyond Mathlib.
- **By hand only:** the standard steps that turn these facts into the words "weakly NP-hard": Partition is NP-hard, and the instance can be written down in polynomial time. Mathlib has no theory of NP-hardness. The Lean instance rounds the numbers to explicit natural numbers, where the write-up uses exact fractions.
