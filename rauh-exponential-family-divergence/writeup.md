# The worst-case divergence from a k-dimensional exponential family is log⌈N/(k+1)⌉

AI-assisted proof (Claude)

**Problem.** J. Rauh, *Optimally approximating exponential families*, Kybernetika 49(2) (2013), 199–215 (arXiv:1111.0483, 2011), Conjecture 29 in the arXiv version (Conjecture 5.4 in the journal). Repeated as open in G. Montúfar and J. Rauh, *Scaling of model approximation errors and expected entropy distances*, Kybernetika 50(2) (2014). The question is credited to Yaroslav Bulatov.

Let X be a set of N states. For an exponential family E on X (with any strictly positive reference measure ν), set

  D_E(P) = inf_{Q ∈ E} D(P‖Q),  and  D_{N,k} = min_{dim E = k} max_{P} D_E(P).

**Conjecture (numerical part).** D_{N,k} = log⌈N/(k+1)⌉ for all 0 ≤ k < N.

Rauh proved this when k+1 divides N (his Theorem 28) and when ⌈N/(k+1)⌉ ≤ 2 (his Section 4). He also showed D_{N,k} ≥ log(N/(k+1)) in general.

## Theorem

For all 0 ≤ k < N, D_{N,k} = log⌈N/(k+1)⌉. More precisely, every exponential family E of dimension k on N states, with any reference measure, satisfies

  max_P D_E(P) ≥ log c,  where c = ⌈N/(k+1)⌉.

The partition models with k+1 blocks of size at most c attain this value.

## Facts used

1. **Exponential families and projections** (Csiszár–Matúš; Rauh §2.2). Write E = {Q_θ(x) = ν(x) exp(⟨θ, A_x⟩)/Z(θ)}, with sufficient statistics A_x ∈ R^h. Their affine hull has dimension k = dim E. Let Ē be the closure of E and M = conv{A_x} the convex support. For every t ∈ M there is a unique Q̄ ∈ Ē with mean Σ_x Q̄(x)A_x = t. If P is any probability distribution with Σ_x P(x)A_x = t, then Q̄ is the generalized rI-projection of P, and D_E(P) = D(P‖Q̄). This is the characterization "P − P_E lies in the normal space N", which Rauh states in §2.2.
2. **Tverberg's theorem.** Any (r−1)(d+1)+1 points in R^d can be split into r parts whose convex hulls share a common point. Repeated points are allowed: the theorem holds for multisets, for example by perturbing and taking a limit, since the conditions are closed.
3. **Log-sum inequality.** If P is a probability distribution supported on a set T, then D(P‖Q) = Σ_{x∈T} P(x) log(P(x)/Q(x)) ≥ (Σ_T P) log(Σ_T P / Σ_T Q) = −log Q(T).

## Proof

*Lower bound.* Let E have dimension k, and let c = ⌈N/(k+1)⌉. The points A_x (x ∈ X) form a multiset of N points in a k-dimensional affine space. Because c − 1 < N/(k+1), we have (c−1)(k+1) + 1 ≤ N. So Tverberg's theorem with d = k and r = c gives a partition X = T_1 ∪ … ∪ T_c (some parts may be padded with the leftover points) and a point t such that t ∈ conv{A_x : x ∈ T_j} for every j.

Let Q̄ ∈ Ē be the distribution with mean t (Fact 1). For each j, pick a probability distribution P_j supported on T_j with mean Σ_x P_j(x)A_x = t. This is possible because t lies in the convex hull of the points of T_j. By Fact 1, D_E(P_j) = D(P_j‖Q̄). By Fact 3, D_E(P_j) ≥ −log Q̄(T_j).

The parts T_j are disjoint, so Σ_j Q̄(T_j) ≤ 1. Hence some j has Q̄(T_j) ≤ 1/c, and then max_P D_E(P) ≥ D_E(P_j) ≥ log c. (If Q̄(T_j) = 0, then D_E(P_j) = ∞.) Since E was arbitrary, D_{N,k} ≥ log c.

*Upper bound.* Because k+1 ≤ N ≤ (k+1)c, we can partition X into k+1 nonempty blocks, each of size at most c, with at least one block of size exactly c. The partition model of this partition has dimension k. By Rauh's Lemma 16, its maximal divergence equals log(coarseness) = log c. So D_{N,k} ≤ log c. ∎

**Remark.** For k = 1 the argument is elementary. Sort the points a_1 ≤ … ≤ a_N on the line and take t = a_c, the median, when N = 2c−1 is odd. Either Q̄(c) ≤ 1/c, so that P = δ_c works, or the left and right points pair up into c−1 pairs (x ≤ c ≤ y) with total mass below 1 − 1/c, so that some pair has mass below 1/c.

## What is proved, what is checked, what is not treated

- **Proved:** the numerical part of the conjecture, for all N and k, by hand. It uses Tverberg's theorem and standard facts about rI-projections. It is also proved in full in Lean; see the last section.
- **Checked numerically** (`check.py`, output in `check_output.txt`): 300 random families with k ∈ {1, 2}, N ≤ 7, and random reference measures. For each, the script finds a Tverberg partition by LP, computes Q̄, recomputes each P_j's projection independently, and confirms max_j D_E(P_j) ≥ log c. The smallest margin was 3.8·10⁻⁴. Separately, a numerical minimization of max_P D_E(P) over 1-dimensional families on 5 states found nothing below log 3, up to optimizer accuracy.
- **Not treated here** (see the earlier claim below)**:** the second clause of Rauh's conjecture, that every dimension-optimal family *containing the uniform distribution* is a partition model, when k+1 does not divide N. The numerics show optimal families without the uniform distribution that are not partition models. For example, on 5 states with k = 1, a family with statistic (0, 0, 0.44, 1, 1) and reference weights (1, 1, 1.45, 0.49, 0.49) has maximal divergence about log 3.
- **Claimed earlier.** Z. He, "Minimax KL approximation and Rauh's Conjecture 5.4" ([Zenodo 24777358](https://zenodo.org/records/24777358), 3 December 2026), states the same formula for all 0 ≤ k < N. It also claims a counterexample to the second part of the conjecture, on which families attain the value. Zenodo deleted the record as spam on 18 December. We read the main theorem in the [paper](https://github.com/eli3360593302-hue/published-preprints/blob/main/papers/s6-r5-original-1758/v1.0/Minimax%20KL%20approximation%20and%20Rauh%E2%80%99s%20Conjecture%205.4.pdf) and the start of its proof, which also uses Tverberg's theorem, but did not check the proof. Its Proposition 2 gives the counterexample explicitly: a two-dimensional family on seven outcomes. A numerical check on a grid agrees with it. The proof here was found separately, and the formula is checked in Lean.

## Lean check

File: [RauhDivergence.lean](RauhDivergence.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean RauhDivergence.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** the whole theorem. `main` says that for 0 ≤ k < N the least value of the largest divergence, over all k-dimensional exponential families on N states, is log ⌈N/(k+1)⌉, and that it is attained.
- **Assumed:** nothing beyond Mathlib. Tverberg's theorem is proved in the file, not assumed.
- **By hand only:** nothing in the theorem. The Lean proof compares divergences directly instead of using rI-projections.
