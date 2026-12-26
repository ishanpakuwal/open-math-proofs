# Short chords in linear chord diagrams are log-concave

**AI-assisted proof (Claude)**

**Source.** Naiomi T. Cameron and Kendra Killpatrick, *Statistics on linear chord diagrams*, Discrete Mathematics & Theoretical Computer Science 21:2 (2019), #11; arXiv:1902.09021 (v4 is the published version). Conjecture 1, Section 2.

**The conjecture.** Let `L_{n,s}` be the number of perfect matchings of {1, …, 2n} (linear chord diagrams with n chords) with exactly s short chords, that is, chords {i, i+1}. Let `L_n(q) = Σ_s L_{n,s} q^s`. This is OEIS A079267. The authors prove that `L_n(q)` is unimodal (their Theorem 1) and conjecture:

> **Conjecture 1.** The coefficients of `L_n(q)` form a log-concave sequence.

**Theorem.** For every n ≥ 1, `L_{n,s}^2 ≥ L_{n,s−1} L_{n,s+1}` for 1 ≤ s ≤ n−1. So Conjecture 1 is true.

`L_n(q)` is *not* real-rooted (for even n it has no real zeros at all; for example `L_2(q) = q^2 + q + 1`), so log-concavity cannot come from Newton's inequalities. The proof below uses a closed form instead.

## 1. A closed form

The authors' Theorem 2 gives the exponential generating function

  `Σ_n L_{n,s} t^n/n! = e^{−u} u^s / (s! (1−u))`, where `u = 1 − √(1−2t)`.

Here `t = u − u²/2 = u/φ(u)` with `φ(u) = 1/(1 − u/2)`. By Lagrange inversion in the form `[t^n] G(u) = [u^n] G(u) φ(u)^n (1 − uφ'(u)/φ(u))` (valid for any power series G), and since `1 − uφ'/φ = (1−u)/(1−u/2)`, we get

  `L_{n,s} / n! = [u^n] (e^{−u} u^s / s!) · (1 − u/2)^{−(n+1)}`.

Hence, with `N = n + 1`,

  **`L_{n,s} = (n!/s!) · b_{n−s}`, where `b_r = [u^r] e^{−u} (1 − u/2)^{−N}`.**   (1)

**Recurrence for b.** The series `B(u) = e^{−u}(1−u/2)^{−N}` satisfies `(1 − u/2) B' = (N/2 − 1 + u/2) B`. Comparing coefficients of `u^r` gives

  `(r+1) b_{r+1} = ((N + r − 2)/2) b_r + (1/2) b_{r−1}`,  with `b_0 = 1` and `b_{−1} = 0`.

Put `c_r = 2^r b_r` (log-concavity is unchanged by this geometric rescaling). Then

  **`(r+1) c_{r+1} = (N + r − 2) c_r + 2 c_{r−1}`,  `c_0 = 1`, `c_1 = N − 2`.**   (2)

For N ≥ 3 every coefficient in (2) is positive, so every `c_r > 0`.

## 2. The ratios of c are decreasing

Assume N ≥ 4 (that is, n ≥ 3). Let `q_r = c_{r+1}/c_r > 0`. By (2), `q_r = T_r(q_{r−1})` for r ≥ 1, where

  `T_r(x) = ((N + r − 2) + 2/x) / (r+1)`,

a decreasing function of x > 0. Let `ρ_r` be the positive root of `(r+1)ρ² − (N+r−2)ρ − 2 = 0`, that is,

  `ρ_r = [(N+r−2) + √((N+r−2)² + 8(r+1))] / (2(r+1))`.

Equivalently, ρ_r is the fixed point `T_r(ρ_r) = ρ_r`.

**Claim.** For all r ≥ 0: `ρ_{r+1} ≤ q_r ≤ ρ_r`.

*Base case r = 0.* `q_0 = N − 2`. Clearly `ρ_0 ≥ N − 2`. And `ρ_1 ≤ N − 2` is equivalent to `√((N−1)² + 16) ≤ 3N − 7`, that is, to `(3N−7)² − (N−1)² − 16 = 8(N−1)(N−4) ≥ 0`, which is true for N ≥ 4.

*Step r − 1 → r (r ≥ 1).* From `ρ_r ≤ q_{r−1} ≤ ρ_{r−1}`, and because T_r is decreasing, `T_r(ρ_{r−1}) ≤ q_r ≤ T_r(ρ_r) = ρ_r`. It remains to show `T_r(ρ_{r−1}) ≥ ρ_{r+1}`.

Write `a = N + r − 2`, `S_1 = √((a−1)² + 8r)` and `S_2 = √((a+1)² + 8(r+2))`, so that `ρ_{r−1} = (a − 1 + S_1)/(2r)` and `ρ_{r+1} = (a + 1 + S_2)/(2(r+2))`. Rationalising, `2/ρ_{r−1} = (S_1 − (a−1))/2`, so

  `T_r(ρ_{r−1}) = (a + 1 + S_1) / (2(r+1))`.

The inequality `T_r(ρ_{r−1}) ≥ ρ_{r+1}` is therefore equivalent to

  `(r+1) S_2 ≤ (a+1) + (r+2) S_1`.

Both sides are positive, so we may square. Use `S_2² = S_1² + 4a + 16` and `(r+2)² − (r+1)² = 2r + 3`. The squared inequality becomes `E ≤ 2(a+1)(r+2) S_1`, where

  `E = (r+1)²(4a + 16) − (a+1)² − (2r+3)((a−1)² + 8r)`.

Since `S_1 ≥ a − 1 ≥ 0`, it suffices that `E ≤ 2(a+1)(r+2)(a−1)`. Substituting `a = r + 2 + t` with `t = N − 4 ≥ 0`, a direct expansion gives

  `E − 2(a+1)(r+2)(a−1) = −4 (r+2)(rt + r + t² + 3t) ≤ 0`.

This proves the claim.

**Consequence.** For r ≥ 1, `q_r ≤ ρ_r ≤ q_{r−1}`. So `(q_r)` is non-increasing, and `c_r² ≥ c_{r−1} c_{r+1}` for all r ≥ 1. The same holds for `b_r = c_r/2^r`.

## 3. Log-concavity of the rows

Let n ≥ 3, 1 ≤ s ≤ n−1, and r = n − s. By (1),

  `L_{n,s}² − L_{n,s−1}L_{n,s+1} = (n!)² [ b_r²/(s!)² − b_{r+1} b_{r−1} / ((s−1)!(s+1)!) ]`
  `= (n!/s!)² [ b_r² − (s/(s+1)) b_{r−1} b_{r+1} ] ≥ (n!/s!)² [ b_r² − b_{r−1} b_{r+1} ] ≥ 0`,

using `b > 0` and Section 2. For n ≤ 2 there is nothing more to check: the rows are (0, 1) for n = 1 and (1, 1, 1) for n = 2, both log-concave. ∎

The proof gives a little more: the sequence `(L_{n,s} · s!)_s`, reversed, is log-concave, and the coefficient sequence of `e^{−u}(1−u/2)^{−N}` is log-concave for every N ≥ 4. (For N = 3 the latter fails at r = 1, which is why n = 2 is checked directly.)

## Checks

`check.py` (exact rational arithmetic; output in `check_output.txt`):

* the recurrence (4) of the paper agrees with a direct count of matchings for n ≤ 6;
* formula (1), with c from (2), reproduces every row for n ≤ 200;
* all rows are log-concave for n ≤ 200;
* `c_r` is log-concave for 4 ≤ N ≤ 120 and r ≤ 400;
* the polynomial identity for `E − 2(a+1)(r+2)(a−1)` and the base-case factorisation, by sympy.


## Prior work

The paper (published version) states the conjecture as open. We found no proof. We searched the citing papers (Young, arXiv:2311.01569 and 2408.17232; Marmor, arXiv:2307.09894), OEIS A079267, GitHub code search, Zenodo and the 10m-u open-problems catalog (2026-12-26). The closed form (1) is a routine consequence of the authors' Theorem 2; the new ingredients are the ratio bounds of Section 2.

## Lean check

`ShortChords.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound).

* **Checked:** Conjecture 1 in full (`log_concave`), with L_(n,s) defined as the number of perfect matchings of 2n points with exactly s chords {i, i+1}, and the closed form (1) (`closed`).
* **Assumed:** nothing. In particular the authors' Theorem 2 and Lagrange inversion are not used. Removing the chord at the last point gives L_(n+1,s) = L_(n,s−1) + (2n−s) L_(n,s) + (s+1) L_(n,s+1) (`recurrence`), and the closed form is checked against this recurrence by induction.
* The ratio bounds of Section 2 are proved without square roots, as two quadratic inequalities between consecutive terms c_(r−1) and c_r (`invariant`).
