# No Gerow–Robson density gives a random balanced sample for any n ≥ 5

**AI-assisted proof (Claude)**

**Question.** P. Bubenik and J. Holbrook, "Densities for random balanced sampling", J. Multivariate Anal. 98 (2007) 350–369, [arXiv:math/0608737](https://arxiv.org/abs/math/0608737).

A random balanced sample (RBS) is a random vector (X\_1, …, X\_n), each coordinate uniform on [−1, 1], with X\_1 + … + X\_n = 0. It lives on the polytope M(n) = {x ∈ [−1,1]ⁿ : Σx\_k = 0}. A Gerow–Robson (G–R) density is a density on M(n) of the form h(x) = f(‖x‖\_∞). Robson (n = 3) and Gerow (n = 4) found G–R densities that give an RBS. Gerow and Holbrook showed there is none for n = 5.

The paper's Theorem 3.4 gives a sufficient condition for non-existence when n ≥ 6: the polynomial B\_n has α\_n + 1 distinct real roots and b\_0 < 0. Its Theorem 3.1 checks this by computer for 6 ≤ n ≤ 250. The paper says: "We conjecture that the condition we will derive for the nonexistence of a G--R density on M(n) holds for all n ≥ 6. While we are unable to prove this, our computational results settle all cases likely to be of practical interest."

**Result.** For every n ≥ 5 there is no G–R density on M(n) whose distribution is an RBS. This is the conclusion the conjecture was meant to give, for all n, by a short analytic proof. The literal condition (real-rootedness of B\_n) is not proved here. `scripts/check_roots.py` confirms it numerically for 6 ≤ n ≤ 60, and shows complex roots for n = 5, as the paper found.

**Setting, from the paper (Section 3).** Let g be the density of ‖X‖\_∞ on [0, 1], and let p = P\_n' be the density on [0, 1] of |Z\_2|, where Z\_2 is defined in the paper's (3.8). By (3.13),
  p(u) = (φ(1+u) + φ(1−u)) / c,  with c a normalising constant,
where φ = f\_m is the density of a sum of m = n − 2 independent uniforms on [−1, 1]. On [0, 1], p is an even polynomial. The RBS condition (3.12) is, by the paper's Proposition 3.3, equivalent to
  Lq(s) = n / (s·D(s)),  D(s) = 1 + (n−1)·M(s),  M(s) = ∫\_0^1 u^{s−1} p(u) du,
for q(t) = g(e^{−t}) ≥ 0, whose Laplace transform is Lq(s) = ∫\_0^1 g(u) u^{s−1} du. This is finite for real s ≥ 1, because g is a probability density. So the identity holds for s ≥ 1 and extends by analytic continuation.

**Proof.**
1. *p is nonincreasing on [0, 1], so p(0) ≥ 1.* For uniforms, f\_m'(y) = (f\_{m−1}(y+1) − f\_{m−1}(y−1))/2. So, with g\_0(u) = φ(1+u) + φ(1−u),
   g\_0'(u) = ½[f\_{m−1}(2+u) − f\_{m−1}(u) − f\_{m−1}(2−u) + f\_{m−1}(−u)] = ½[f\_{m−1}(2+u) − f\_{m−1}(2−u)] ≤ 0,
   since f\_{m−1} is even and nonincreasing in |y|, and 0 ≤ 2 − u < 2 + u. A nonincreasing probability density on [0, 1] has p(0) ≥ 1.
2. *The u² coefficient c\_1 of p is negative when n ≥ 5.* g\_0''(0) = ½[f\_{m−1}'(2+) + f\_{m−1}'(2−)]. For m − 1 ≥ 3, f\_{m−1} is C¹ and strictly decreasing on (0, m−1), which contains 2. For m − 1 = 2, f\_2(y) = (2−|y|)/4 gives −1/8. Either way g\_0''(0) < 0.
3. *Continuation of M.* For Re s > −2, M(s) = p(0)/s + ∫\_0^1 u^{s−1}(p(u) − p(0)) du, because p(u) − p(0) = c\_1u² + O(u⁴).
4. *D < 0 on (−2, 0).* There the integral is ≤ 0 by step 1, and p(0)/s ≤ −p(0)/2 ≤ −1/2. So D(s) ≤ 1 − (n−1)/2 < 0 for n ≥ 4. Also D > 0 on (0, ∞), and s·D(s) → (n−1)p(0) ≠ 0 as s → 0. So R(s) := n/(s·D(s)) has no pole on the real half-line (−2, ∞).
5. *R vanishes at −2.* By steps 2 and 3, ∫\_0^1 u^{s−1}(p(u) − p(0)) du ∼ c\_1/(s+2) → −∞ as s → −2. So D has a simple pole at −2, and R is analytic near −2 with R(−2) = 0.
6. *Contradiction.* Let σ\_c be the abscissa of convergence of Lq. Lq is analytic for Re s > σ\_c and equals R there.
   - If σ\_c < −2, then Lq(−2) = ∫\_0^∞ q(t) e^{2t} dt > 0, because q ≥ 0 is not a.e. zero. But Lq(−2) = R(−2) = 0.
   - If σ\_c ≥ −2, then by Landau's theorem for Laplace transforms of nonnegative functions (Widder, *The Laplace Transform*, Ch. II, Thm 5b), the real point σ\_c is a singularity of Lq. But R is analytic in a neighbourhood of every real point of [−2, ∞), by steps 4 and 5, and Lq = R to its right. So Lq continues analytically across σ\_c. This contradicts Landau's theorem.

So no probability density g works, and no G–R density gives an RBS. ∎

For n = 3 and 4, p is constant (c\_1 = 0), D has no pole at −2, and the argument correctly fails: those are the Robson and Gerow densities. For n = 5 it reproves Gerow–Holbrook. There R = 115(s+2)/(23s² + 130s + 192), which vanishes at −2 and has only the complex poles −65/23 ± i√191/23.

**Checks.** `scripts/check_decreasing.py`, for 5 ≤ n ≤ 40, computes p exactly (sympy). It confirms that p is nonincreasing on a grid, that c\_1 < 0, that p(0) > 1 (p(0) = 24/23 for n = 5, as in the paper), and that max D < 0 on (−2, 0). `scripts/check_roots.py`, for 5 ≤ n ≤ 60, computes the roots of B\_n. All are real for n ≥ 6, the largest lies in (−3, −2), and n = 5 has a complex pair.

**Lean.** Not complete (proof by hand). The RBS condition is the paper's Proposition 3.3, derived from the geometry of M(n), and the proof uses densities of uniform sums and Landau's theorem. Small.

**Earlier claims.** None found. Searched:
- our own results;
- OpenAlex: 5 citers, none on this question. Antithetic-sampling survey arXiv 2110.15124 (Statist. Sci. 2024): cites the paper for constructions only. Henriksson, Zenodo 24968980 (Dec 2026, p-value mergers): uses the existence of balanced couplings only;
- He's index; DataCite;
- GitHub README, issue and code searches, including isitsolved/journal; KAVentures catalogue;
- web search.

The JMVA journal version is unread. arXiv has only v1.
