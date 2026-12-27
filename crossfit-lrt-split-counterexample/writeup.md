# The equal split does not always minimise the cross-fit LRT diameter

**AI-assisted proof (Claude)**

## Source

Robin Dunn, Aaditya Ramdas, Sivaraman Balakrishnan, Larry Wasserman, *Gaussian universal likelihood ratio testing*, arXiv 2104.14676 (v3), Biometrika 110(2), 2023. Section 3.1: "In the cross-fit case, we conjecture that p0 = 0.5 minimizes the expected squared diameter." Supplement S4 repeats it and gives simulations at α = 0.1. (Catalog: 10m-u/open-problems-catalog Q563, status open.)

**Setting.** Y_1, …, Y_n are iid N_d(θ*, I_d), with n even. The data are split into parts of sizes n_0 + n_1 = n with p = n_0/n. Write Ȳ_j for the part means and L_j for the part likelihoods. The cross-fit set is

    C = { θ : ½ [ L_0(Ȳ_1)/L_0(θ) + L_1(Ȳ_0)/L_1(θ) ] < 1/α }.

**Question.** Does n_0 = n_1 minimise E[diam(C)²]?

## Answer: no

**Theorem.** Fix d ≥ 1, an even n ≥ 4 and a split with p = n_0/n ≠ 1/2. Put q = max(p, 1−p), L = log(2/α) and M = L − log 2. If d ≥ 2 and

    16M − 8L/q > 4d/(p(1−p)),                                       (1)

or if d = 1 and

    16M − 16√(2/π)·√M − 8L/q > 4/(p(1−p)),                          (1')

then the split with p gives a strictly smaller E[diam(C)²] than the equal split. Since 8/q < 16, both conditions hold for all small enough α. So for every d and every even n ≥ 4, the conjecture fails for all small enough α.

Concrete instances: n = 10, n_0 = 3, n_1 = 7. For d = 2, (1) holds when α < 4.3·10⁻⁵. For d = 1, the crude bound (1') holds when α < 2.2·10⁻⁸. The numerics below show that the conjecture already fails at α = 0.01 (d = 1 and d = 2).

## Proof

**Reduction.** L_0(Ȳ_1)/L_0(θ) = exp((n_0/2)(|θ − Ȳ_0|² − D²)) with D = |Ȳ_0 − Ȳ_1|, and similarly for the other term. Let u = √n θ and s = √n D. Then C (in u coordinates, where diameters scale by √n) is

    K = { u : e^{A(u)} + e^{B(u)} < c },   A = (p/2)(|u − U_0|² − s²),   B = ((1−p)/2)(|u − U_1|² − s²),

with c = 2/α and |U_0 − U_1| = s. Since Ȳ_0 − Ȳ_1 ∼ N(0, (1/n_0 + 1/n_1) I_d), we get s² = W/(p(1−p)) with W ∼ χ²_d. So E[diam(C)²] = E[diam(K)²]/n, and it suffices to compare E[diam(K)²].

**Upper bound for the split p.** Both terms are positive, so on K we have A < L and B < L. Hence K lies in the intersection of the ball around U_0 of radius √(s² + 2L/p) and the ball around U_1 of radius √(s² + 2L/(1−p)). The smaller radius is √(s² + 2L/q). So

    diam(K)² ≤ 4s² + 8L/q,   and   E diam(K)² ≤ 4d/(p(1−p)) + 8L/q.

**Lower bound for the equal split.** With p = 1/2, K contains the set where A < M and B < M (because then e^A + e^B < 2e^M = c). That set is the intersection of two balls of the same radius r = √(s² + 4M) whose centres are s apart.

- d ≥ 2: since r > s/2, the intersection contains a (d−1)-dimensional disc through the midpoint, perpendicular to U_1 − U_0, of radius √(r² − s²/4). Hence diam(K)² ≥ 4(r² − s²/4) = 3s² + 16M ≥ 16M.
- d = 1: the intersection is an interval of length 2r − s ≥ 4√M − s, so diam(K)² ≥ max(0, 4√M − s)² ≥ 16M − 8√M·s. Here s = 2|Z| with Z standard normal, so E s = 2√(2/π) and E diam(K)² ≥ 16M − 16√(2/π)·√M.

**Comparison.** Under (1) or (1'), the upper bound for the split p is below the lower bound for the equal split. So the split p has the smaller expected squared diameter. ∎

**Why it happens.** For small α the set is cut out by whichever likelihood term is steeper. With an unbalanced split, the larger part gives a ball of radius about √(2L/q), and q > 1/2. With the equal split both balls have radius about √(4L). So asymptotically E diam² ≈ 8L/q for an unbalanced split, against 16L for the equal one. The cost of the unbalanced split, a larger distance s between the two means, does not grow with L.

## Numerical picture (not part of the proof)

d1.py computes E[diam(K)²] for d = 1 by root-finding and quadrature over W ∼ χ²_1. These are the values in u units, by p:

| α     | p = 0.1 | 0.2  | 0.3  | 0.4  | 0.45 | 0.5  |
|-------|---------|------|------|------|------|------|
| 0.001 | 108.2 | **95.7** | 96.2 | 98.9 | 99.96 | 100.3 |
| 0.01  | 84.4  | 69.9 | **67.65** | 67.95 | 68.2 | 68.3 |
| 0.02  | 76.6  | 61.8 | 59.0 | **58.67** | 58.75 | 58.79 |
| 0.05  | 65.8  | 50.9 | 47.4 | 46.5 | 46.34 | **46.32** |
| 0.1   | 56.9  | 42.4 | 38.5 | 37.3 | 37.04 | **36.98** |

The equal split looks optimal for α ≥ 0.05 (including the authors' α = 0.1), and is beaten for α ≤ 0.02.

mc.py is an independent Monte Carlo check from raw data (n = 10, d = 1, α = 0.001, 20,000 data sets, common random numbers, set found on a grid). Its means of diam(C)² are 9.593 ± 0.006 for n_0 = 3, 9.865 ± 0.002 for n_0 = 4, and 10.010 ± 0.005 for n_0 = 5. The quadrature predicts 9.615, 9.892 and 10.035; the small gap is the grid resolution.

d2.py (d = 2, boundary tracing, 40-node Gauss–Laguerre in W): at α = 0.01 it gives 101.6, 95.5, 96.3 and 97.7 for p = 0.2, 0.3, 0.4 and 0.5, so p = 0.3 beats the equal split. At α = 0.1 the equal split wins (60.8 against 61.6 at p = 0.4).

## What stays open

Whether the equal split is optimal for moderate α (for example α ≥ 0.05, which covers the authors' α = 0.1) remains open. The numerics suggest a threshold α_0(d), and in d = 1 it lies between 0.02 and 0.05.

Lean: see "Lean check" at the end.

**Claimed earlier.** DannyExperiments, "Unequal splits can shrink cross-fit Gaussian confidence sets" ([Zenodo 24571971](https://doi.org/10.5281/zenodo.24571971), 26 November 2026), states a counterexample to the conjecture with four observations, and a comparison of unequal splits for a fixed sample size as α tends to 0. We read the abstract, not the proof. The proof here was found separately, and the failure for small α is checked in Lean. Both leave moderate α open. The published Biometrika version of the original paper was not read; the arXiv v3 still states the conjecture.

## Lean check

File: [CrossFitSplit.lean](CrossFitSplit.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean CrossFitSplit.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** `equal_split_not_optimal`: for every d ≥ 1 and every split into two nonempty parts of different sizes, there is an α₀ such that for all α below α₀ the uneven split has smaller expected squared diameter than every equal split. `beats_two` gives the explicit condition (1) for d ≥ 2.
- **Assumed:** Nothing beyond Mathlib. The model is stated from the definitions: independent Gaussian samples, and the expected value as an integral.
- **By hand only:** the sharper explicit condition for d = 1, and the numerical results.
