# Permutations with few inversions: proof of Conjecture 15 of Claesson, Franklín and Steingrímsson

AI-assisted proof (Claude)

## The problem

**Source.** A. Claesson, A. F. Franklín and E. Steingrímsson, *Permutations with few inversions*, Electron. J. Combin. 30(4) (2023), P4.7, Conjecture 15. It is reproduced as Conjecture 15 on p. 55 of Franklín's doctoral thesis. The arXiv version (2305.09457v1, May 2023) does not contain it. The open-problems catalogue 10m-u/open-problems-catalog lists it as Q4430, still open as of 11 October 2026.

**Setup.**
- I_n(k) is the number of permutations of [n] with k inversions.
- For an integer j, S_j(x) = Σ_{n≥0} I_n(n−j) xⁿ.
- C(x) = Σ Catalan(n) xⁿ.

The paper proves S_j = (xC)^j S_0 for j ≥ 0 (Theorem 3), and S_0 = R(xC) with R(y) = (1−y)/(1−2y)·∏_{k≥1}(1−y^k) (Theorem 4).

**Conjecture 15.** For every i ≥ 1 there is a polynomial P_i ∈ ℤ[x] of degree 3i − 2 such that

  xⁱ S_{−i}(x) = S_0(x) C(x)^{−i} + P_i(x)/(1−x)ⁱ.

The authors checked it for i ≤ 50, with series truncated at 150 terms, and listed P_1, …, P_4.

## Result

**Theorem.** Conjecture 15 holds for every i ≥ 1, with an explicit P_i. Write E(q) = ∏_{k≥1}(1−q^k) = Σ e_m q^m (Euler), and

  f(n, s) = [q^s] E(q)(1−q)^{−n} = Σ_{m≤s} e_m·binom(n−1+s−m, s−m) (for n ≥ 1; f(0, s) = e_s).

Then

  P_i(x) = (1−x)ⁱ · [ −Σ_{p=1}^{i} c_{i,p} x^{i−p} + xⁱ T_i(x) + xⁱ Π_i(x) ],

where:
- c_{i,p} = [q^{i−p}] E(q)(1−q)^p;
- T_i(x) = Σ_{s=0}^{i−1} Σ_{m=0}^{s} e_m g_{s−m}(x), with g_0 = 1/(1−x) and g_t = x/(1−x)^{t+1} for t ≥ 1;
- Π_i(x) = Σ_{n=0}^{i−2} xⁿ Σ_λ f(n, n+i−|λ|), where λ runs over the partitions with at least two parts, all parts > n, and |λ| ≤ n+i.

This P_i has integer coefficients and degree exactly 3i − 2, with leading coefficient (−1)ⁱ for i ≥ 2. (P_1 = 2x − 1.)

## Proof

**Step 1 (truncating Euler's product).** For n ≥ 0,

  I_n(k) = [q^k] ∏_{j=1}^{n} (1−q^j)/(1−q)ⁿ = [q^k] E(q)·Q_n(q)·(1−q)^{−n},

where Q_n(q) = ∏_{j>n} (1−q^j)^{−1} = Σ_{λ: all parts > n} q^{|λ|}. Take k = n + i. Only partitions λ with |λ| ≤ n + i matter. They are:
- the empty partition;
- the one-part partitions (p), with n < p ≤ n + i;
- for n ≤ i − 2 only, partitions with two or more parts.

Hence

  S_{−i}(x) = A_i(x) + T_i(x) + Π_i(x),
  A_i = Σ_{n≥0} f(n, n+i) xⁿ,  T_i = Σ_{n≥0} Σ_{s=0}^{i−1} f(n, s) xⁿ,

and Π_i is as above, a polynomial of degree at most i − 2. Since Σ_{n≥0} binom(n−1+t, t) xⁿ = g_t(x), the closed form of T_i follows.

**Step 2 (Lagrange inversion for all integer exponents).** Let φ(q) = 1/(1−q) and let w = xφ(w), so w(1−w) = x and w = xC(x). Then 1 − xφ'(w) = (1−2w)/(1−w).

The Lagrange inversion formula in its form for all integers says: for every integer k and every integer n (positive or negative),

  [xⁿ] w^k/(1 − xφ'(w)) = [q^{n−k}] φ(q)ⁿ.

(See I. Gessel, *Lagrange inversion*, J. Combin. Theory Ser. A 144 (2016), Section 2.) For negative n, φⁿ = (1−q)^{|n|} is a polynomial. Apply this with k = m − i and multiply by e_m. Summing over m gives

  Σ_{n∈ℤ} xⁿ [q^{n+i}] E(q)(1−q)^{−n} = w^{−i} E(w)(1−w)/(1−2w).

The sum is formally fine: w^{m−i} has order m − i in x.

The terms with n < 0 survive only for −i ≤ n ≤ −1. They form the Laurent polynomial L_i(x) = Σ_{p=1}^{i} c_{i,p} x^{−p}. So

  A_i = w^{−i}·R(w) − L_i,  R(w) = (1−w)E(w)/(1−2w).

**Step 3 (the case i = 0 gives S_0).** For i = 0 there is no correction in Step 1 and none in Step 2. So S_0 = A_0 = R(w). This recovers the paper's Theorem 4. Therefore A_i = (xC)^{−i} S_0 − L_i. Combining with Step 1:

  xⁱ S_{−i} = C^{−i} S_0 + [ −xⁱ L_i + xⁱ T_i + xⁱ Π_i ] = C^{−i} S_0 + P_i/(1−x)ⁱ.

**Step 4 (P_i is a polynomial of degree 3i − 2).**
- xⁱ L_i = Σ_p c_{i,p} x^{i−p} has degree at most i − 1.
- Each (1−x)ⁱ g_t (t ≤ i − 1) is a polynomial of degree at most i − 1.

So the first two terms of P_i have degree at most 2i − 1.

For the third term, look at n = i − 2 in Π_i. The only partition with two or more parts, all ≥ i − 1, of size at most 2i − 2 is (i−1, i−1). It contributes f(i−2, 0) = 1. So Π_i has degree exactly i − 2 with leading coefficient 1, and (1−x)ⁱ xⁱ Π_i has degree 3i − 2 with leading coefficient (−1)ⁱ.

For i ≥ 2 we have 3i − 2 > 2i − 1, so deg P_i = 3i − 2. For i = 1, Π_1 = 0 and P_1 = (1−x)(−1 + x/(1−x)) = 2x − 1, of degree 1 = 3·1 − 2. All coefficients are integers. ∎

The formula reproduces the paper's P_1, …, P_4 exactly, for example P_2 = −1 + 4x − 4x² + x³ + x⁴.

## What is checked, and how

- **`check.py`** (output in `check_output.txt`). It computes I_n(k) exactly for n ≤ 80 and compares, for each i ≤ 15, the series (xⁱS_{−i} − S_0C^{−i})(1−x)ⁱ with the P_i of the theorem. All coefficients agree through about x^64 or beyond, and deg P_i = 3i − 2 in every case. This independently tests Steps 1–3.
- **Lean.** Conjecture 15 is proved in full in `FewInversions.lean`; see the last section.

## Prior work and status

- **Claimed earlier, twice.** V. Jandhyala, "The superdiagonals of the Mahonian triangle" ([Zenodo 24536366](https://doi.org/10.5281/zenodo.24536366), 25 November 2026), states a proof of the full conjecture with an explicit formula for the polynomial, partly checked in Lean at first. Version 2 (17 December 2026) says that it is fully checked in Lean ([README](https://github.com/jvvk/mathematics)). DannyExperiments, "Exact generating functions for Mahonian superdiagonals" ([Zenodo 24721904](https://doi.org/10.5281/zenodo.24721904), 1 December 2026), states another. We read the abstracts, not the proofs. The proof here was found separately, and the full conjecture is checked in Lean.
- google-deepmind/formal-papers-2023 has no entry for this paper.
- The method here (Euler's product plus Lagrange inversion) is close to how such diagonal generating functions are usually handled. The paper itself derives S_0 differently. So this argument may be known to experts without having been written down for Conjecture 15.

## Lean check

File: [FewInversions.lean](FewInversions.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean FewInversions.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** the whole conjecture. `conjecture_15` says that for every i ≥ 1 there is an integer polynomial P_i of degree exactly 3i − 2 with xⁱ S_{−i}(x) = S_0(x) C(x)^{−i} + P_i(x)/(1−x)ⁱ, and `S_coeff` ties the series S_{−i} to the actual inversion counts I_n(n+i).
- **Assumed:** nothing beyond Mathlib. Lagrange inversion is not assumed: the Lean proof uses the recurrence I_n(k) = I_n(k−1) + I_{n−1}(k) − I_{n−1}(k−n) instead.
- **By hand only:** the explicit formula for P_i in the write-up. Lean proves existence and the degree by a different route.
