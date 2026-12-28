# The chance that a random monic p-adic polynomial splits: the third asymptotic term, and the real zeros of G

**AI-assisted proof (Claude)**

**In short.** Buhler, Goldstein, Moews and Rosenberg (BGMR), "The probability that a random monic p-adic polynomial splits", arXiv math/0404057 (2004), Experimental Math. 15 (2006) 21–32, ask three open questions in their Section 6. We answer two of them for every integer q ≥ 2:

* **Open question 3 = their Conjecture 9.4 (true).** For every integer q > 2, log\_q r\_n = −n²/(2(q−1)) − ½ n log\_q n + (½ + W̄\_q(log\_q n)) n + O(1), with W̄\_q continuous and of period 1. They proved this for q = 2 only (their Theorem 7.1).
* **Open question 2 (yes).** For every integer q ≥ 2, all zeros of G(t) = Σ\_n r\_n q^{−C(n+1,2)} t^n are real and negative.

The proof is short. The key fact is that G is a limit of polynomials with only real negative zeros. Newton's inequalities then make the sequence s\_n strongly log-concave, and this gives the recursion (41) that BGMR showed implies Conjecture 9.4. Both answers are proved in Lean in full (Section 6).

## 1. Setting and notation (BGMR)

Here q ≥ 2 is an integer, and r\_n is the probability that a random monic degree-n polynomial over a local ring with residue field of size q splits into linear factors; r\_0 = r\_1 = 1. The following are all from BGMR.

* s\_n = r\_n / q^{C(n+1,2)}. So s\_0 = 1 and s\_1 = 1/q.
* (21): r\_n = Σ\_{b ∈ ℕ^q, |b| = n} Π\_i s\_{b\_i}. In power series this says F = G^q, where F = Σ r\_n t^n and G = Σ s\_n t^n.
* Lemma 7.4: for n ≥ 2, s\_n = β\_n Σ'\_{|b|=n} Π s\_{b\_i}. Here β\_n = 1/(q^{C(n+1,2)} − q), and Σ' is the sum over those b with at least two positive entries.
* (41), which they prove for q = 2 only (Theorem 9.2): log\_q s\_n = log\_q β\_n + (q−y) log\_q s\_x + y log\_q s\_{x+1} + O(1), where n = qx + y with 0 ≤ y ≤ q.
* Section 9, after Lemma 9.3: "If (41) were to hold when q > 2, applying Lemma 9.3 to (41) and then applying Theorem 8.1 would give Conjecture 9.4."

So Conjecture 9.4 follows once (41) is proved for every integer q > 2. We prove (41) in Section 4 and then carry out the deduction in Section 5.

Let Λ be the linear map on power series with Λ(t^n) = q^{−C(n+1,2)} t^n. Then **G = Λ(G^q)**, because the coefficient of t^n on the right is q^{−C(n+1,2)} r\_n = s\_n.

## 2. G is a limit of polynomials with only real negative zeros

Call a real polynomial \*good\* if its coefficients are positive and its zeros are all real. A good polynomial has all its zeros negative.

**Lemma 1.** If f is good of degree N, then so is Λf.

*Proof.* Write c = ½ ln q and q^{−C(k+1,2)} = e^{−c k²} · e^{−c k}. The factor e^{−ck} replaces f(t) by f(e^{−c} t), which keeps f good. It remains to apply k ↦ e^{−c k²}.

(i) *A linear factor.* Fix β with 0 < β < 1/N. Apply the multiplier 1 − βk to f. The result is g = f − β t f′, whose coefficients (1 − βk) a\_k stay positive for k ≤ N.

Put u = −t, and let p(u) = f(−u). Then p has positive zeros u\_1 ≤ … ≤ u\_N, counted with multiplicity. Let h(u) = u^{−1/β} p(u) on (0, ∞). Then g(−u) is a nonzero constant times u^{1+1/β} h′(u).

* h(u) → ±∞ as u → 0⁺.
* h(u) → 0 as u → ∞, because N − 1/β < 0.
* h vanishes exactly at the u\_i.

By Rolle, h′ has a zero strictly between consecutive distinct u\_i, and a zero in (u\_N, ∞), since h(u\_N) = 0 and h → 0 at infinity. A zero of p of multiplicity m is a zero of h′ of multiplicity m − 1. Counting with multiplicity, g(−u) has at least N positive zeros. Since deg g = N, all zeros of g are real.

(ii) *The Gaussian factor.* For m > cN², each factor 1 − c k²/m is positive on 0 ≤ k ≤ N. It splits as (1 − √(c/m) k)(1 + √(c/m) k).

* A factor 1 − βk with β < 1/N is handled by (i).
* A factor 1 + αk with α > 0 gives f + α t f′. By the same Rolle argument with h(u) = u^{1/α} p(u), whose limits are 0 at u → 0⁺ and ±∞ at u → ∞, this is good too.

So the multiplier (1 − c k²/m)^m maps f to a good polynomial of degree N. As m → ∞ these polynomials converge coefficientwise to Σ e^{−ck²} a\_k t^k, and the leading coefficient tends to e^{−cN²} a\_N > 0. A limit of real-rooted polynomials of fixed degree whose leading coefficients stay away from 0 is real-rooted, by continuity of roots. Its coefficients are positive, so it is good. ∎

(Lemma 1 is the classical fact, going back to Laguerre and Pólya–Schur, that (Q^{k²}), with 0 < Q < 1, is a multiplier sequence. The proof is included so that nothing is assumed.)

**Lemma 2.** Let G\_0 = 1 + t/q and G\_{k+1} = Λ(G\_k^q). Then:

* each G\_k is good, of degree q^k, with constant term 1 and t-coefficient 1/q;
* for every n, the coefficient [t^n] G\_k converges to s\_n as k → ∞.

*Proof.* Goodness follows by induction from Lemma 1, since a product of good polynomials is good. The constant term stays 1. The t-coefficient of G\_k^q is q · (1/q) = 1, and Λ multiplies it by q^{−1}.

For convergence, write c\_n^{(k)} = [t^n] G\_k. For n ≥ 2,

c\_n^{(k+1)} = q^{−C(n+1,2)} (q c\_n^{(k)} + P\_n(c\_1^{(k)}, …, c\_{n−1}^{(k)})),

where P\_n is a fixed polynomial with nonnegative coefficients. The same identity holds with every c^{(k)} replaced by s, because G = Λ(G^q).

The contraction factor is q^{1−C(n+1,2)} ≤ q^{−2} < 1. Induction on n, using c\_1^{(k)} = s\_1, shows c\_n^{(k)} → s\_n. ∎

## 3. Answer to Open Question 2, and strong log-concavity

**Theorem A.** For every integer q ≥ 2, G is an entire function whose zeros are all real and negative. There are infinitely many of them.

*Proof.* Write G\_k(z) = Π\_i (1 + z/x\_i) with x\_i > 0. Then Σ\_i 1/x\_i = [t]G\_k = 1/q, so |G\_k(z)| ≤ e^{|z|/q} for all k. By Montel's theorem, a subsequence converges locally uniformly to an entire function g. By Lemma 2 its Taylor coefficients are the s\_n, so g = G, and the whole sequence converges.

G(0) = 1, so G is not identically zero. By Hurwitz's theorem, every zero of G is a limit of zeros of the G\_k, which lie in (−∞, 0). So every zero is real and ≤ 0, and 0 itself is not a zero.

Every s\_n is positive (r\_n > 0), so G is not a polynomial. G has order 0 (BGMR, Section 6), so by Hadamard it is a product over its zeros, and the product must be infinite. ∎

**Theorem B (Newton step).** For all m ≥ 1, R\_m := s\_{m+1} s\_{m−1} / s\_m² ≤ m / (q(m+1)) < 1/q.

*Proof.* G\_k^q is good, of degree N = q^{k+1}. For real-rooted polynomials, Newton's inequalities give, for 1 ≤ m < N,

a\_m² ≥ a\_{m−1} a\_{m+1} (1 + 1/m)(1 + 1/(N−m)) ≥ (1 + 1/m) a\_{m−1} a\_{m+1}.

Let k → ∞. By Lemma 2 the coefficients of G\_k^q converge to those of G^q = F, which are the r\_n. Hence r\_m² ≥ (1 + 1/m) r\_{m−1} r\_{m+1}.

Since C(m+2,2) + C(m,2) − 2C(m+1,2) = 1, we have R\_m = q^{−1} r\_{m+1} r\_{m−1} / r\_m² ≤ m/(q(m+1)). ∎

For q = 2, Theorem B gives R\_m ≤ m/(2(m+1)) < 1/2. This contains BGMR's Lemma 9.1, which needed two pages of estimates.

**Theorem B′ (a shorter route to s\_{m+1}s\_{m−1} ≤ s\_m²/q, without real zeros).** This weaker bound is all that Section 4 uses. It needs no real zeros, no Newton inequalities and no limits.

*Classical fact.* Call a nonnegative sequence (a\_k)\_{k≥0} \*log-concave without gaps\* if a\_i a\_{j+1} ≤ a\_{i+1} a\_j for all i ≤ j. This holds, for example, when a is positive on 0..L, zero beyond L, and satisfies a\_{k−1}a\_{k+1} ≤ a\_k² there. The convolution of two such sequences is again such a sequence. Proof: the Toeplitz matrices (a\_{r−k}) and (b\_{k−s}) have nonnegative 2×2 minors, and by the Cauchy–Binet formula so does their product (c\_{r−s}), with c = a ∗ b.

*Proof of B′ by induction on m.* Suppose s\_0, …, s\_m are positive and satisfy the bound below m; for m = 1 there is nothing to assume. Put x\* = s\_m²/s\_{m−1}, and let c be the sequence s\_0, …, s\_m, x\*, 0, 0, …. It is log-concave without gaps, hence so is P = c^{∗q}. The coefficient P\_k depends only on c\_0, …, c\_k. So P\_k = q^{C(k+1,2)} s\_k for k ≤ m.

Separate the terms of P\_{m+1} that contain c\_{m+1}: P\_{m+1} = q x\* + Σ′, where Σ′ depends only on s\_0, …, s\_m. In the same way, q^{C(m+2,2)} s\_{m+1} = q s\_{m+1} + Σ′. Write A = q^{C(m+2,2)} > q.

Log-concavity of P at m, together with 2C(m+1,2) − C(m,2) = C(m+2,2) − 1, gives q x\* + Σ′ ≤ A x\*/q. Hence

s\_{m+1} = Σ′/(A − q) ≤ x\*(A/q − q)/(A − q) ≤ x\*/q.

Also s\_{m+1} > 0, because Σ′ ≥ s\_m s\_1 > 0. ∎

The real-zero argument above is still needed for Open Question 2, and it gives the sharper factor m/(m+1).

## 4. Proof of (41) for every integer q ≥ 2

Let a\_m = −ln s\_m for m ≥ 0, and λ = ln q > 0. Theorem B (or B′) says a\_{m+1} − 2a\_m + a\_{m−1} ≥ λ for all m ≥ 1. So b\_m = a\_m − (λ/2) m² is convex on ℕ.

Fix n ≥ 2. Write n = qx + y with 0 ≤ y < q, and let e\* be the balanced q-tuple: y entries equal to x + 1 and q − y entries equal to x. For any d ∈ ℕ^q with |d| = n, e\* is majorized by d, so Σ b\_{d\_i} ≥ Σ b\_{e\*\_i} because b is convex. Hence

Π\_i s\_{d\_i} = exp(−Σ b\_{d\_i} − (λ/2) Σ d\_i²) ≤ B\_n · q^{−(Σ d\_i² − Σ e\*\_i²)/2},

where B\_n = s\_x^{q−y} s\_{x+1}^y.

Write d = e\* + e with Σ e\_i = 0, and order the coordinates so that the first y entries of e\* are x + 1. Then

Σ d\_i² − Σ e\*\_i² = 2 Σ\_{i≤y} e\_i + Σ e\_i² = Σ\_{i≤y} ((e\_i + 1)² − 1) + Σ\_{i>y} e\_i².

Summing over all e ∈ ℤ^q, we get Σ\_{|d|=n} Π s\_{d\_i} ≤ K B\_n, where K = q^{q/2} θ^q and θ = Σ\_{j∈ℤ} q^{−j²/2} < ∞.

Σ' is a subsum of this sum, so Σ' ≤ K B\_n. For n ≥ 2 the balanced tuple has at least two positive entries, so it appears in Σ', and Σ' ≥ B\_n. With Lemma 7.4 this gives

log\_q s\_n = log\_q β\_n + (q−y) log\_q s\_x + y log\_q s\_{x+1} + O(1), with |O(1)| ≤ log\_q K.

That is (41). The case y = q in BGMR's convention is the same tuple as y = 0 with x + 1 in place of x. ∎

## 5. Conjecture 9.4

We follow the route BGMR describe. Let Ω\_n = log\_q s\_n − w\_n, with w\_n as in their Lemma 9.3 (w\_n = −n²/(2(1−q^{−1})) − ½ n log\_q n, w\_0 = 0). Then Ω\_0 = 0.

By (41) and Lemma 9.3 (the parts a\_i are x or x + 1, so |a\_i − n/q| < 1), Ω\_n = (q−y)Ω\_x + yΩ\_{x+1} + ω\_n for n ≥ 2, with ω\_n = O(1). This is recursion (28) with κ = 0. Their Theorem 8.1 gives Ω\_n = W(log\_q n) n + O(1), with W continuous and of period 1.

Finally, log\_q r\_n = C(n+1,2) + w\_n + Ω\_n. Since n²/2 − n²/(2(1−q^{−1})) = −n²/(2(q−1)),

log\_q r\_n = −n²/(2(q−1)) − ½ n log\_q n + (½ + W(log\_q n)) n + O(1).

This is (44) with W̄\_q = W. ∎

The proof also covers q = 2, and gives a shorter proof of BGMR's Theorem 7.1.

## 6. Lean

[lean/BGMR.lean](lean/BGMR.lean) is about 2,210 lines and compiles as a single file against Mathlib v4.36.0 in about 35 s. It uses only the standard axioms (propext, Classical.choice, Quot.sound). Both answers are in Lean in full.

**The sequence.** BGMR, Section 5: "we regard q as a variable, and define the sequence of rational functions (r\_n)" by r\_0 = r\_1 = 1 and F = G^q, where F = Σ r\_n t^n and G = Σ r\_n t^n / q^{C(n+1,2)} (their (12)–(14)). From there on, r\_n means this sequence, and Conjecture 9.4 is a statement about it for every integer q > 2. **Lean proves Conjecture 9.4 for this sequence in full, for every integer q ≥ 2.**

* `BG.conjecture_9_4_BGMR`: for `BG.rBGMR q`, the Section 5 sequence built by recursion, there are a continuous W of period 1 and a K such that, for all n ≥ 1, |log\_q r\_n − (−n²/(2(q−1)) − ½ n log\_q n + (½ + W(log\_q n)) n)| ≤ K.
* `BG.conjecture_9_4'`: the same conclusion for any r with r 0 = r 1 = 1 and BGMR's identity (21) for all n. Here (21) is written exactly: r\_n is the sum, over b ∈ ℕ^q with |b| = n (Mathlib's `Nat.antidiagonalTuple q n`), of ∏\_i r(b\_i)/q^{C(b\_i+1,2)}.
* `BG.exists_hyp` and `BG.hyp_unique`: these hypotheses have exactly one solution, namely the Section 5 sequence. For n ≥ 2 the identity can be solved for r\_n, because q^{1−C(n+1,2)} ≠ 1. So the hypotheses are not empty.

**Proved inside the file, not assumed:**

* Log-concavity of convolutions, via 2×2 Cauchy–Binet.
* Theorem B′.
* The bounds (41), with an explicit K, via the supporting line of the concave sequence ln s\_k + (ln q/2)k².
* The step from (41) to the third term, the analogue of Lemma 9.3, with an explicit bound for the error term.
* BGMR's Theorem 8.1 for bounded error terms. This uses a direct argument with no trees. Let Ω̃ be the piecewise-linear interpolation of Ω. Then Ω̃(t) − qΩ̃(t/q) is bounded for t ≥ 2, and W(u) = lim\_J Ω̃(q^{u+J})/q^{u+J}, written as a convergent series of continuous functions.

**Probability.** For prime powers q, r\_n is the probability that a random monic polynomial splits. That is BGMR's Theorem 1.1. It is cited as background and is not used in the proof.

**Open Question 2 in Lean.** `BQ.open_question_2_BGMR`: for every integer q ≥ 2 and every z ∈ ℂ, the series G(z) = Σ\_n s\_n z^n with s\_n = r\_n/q^{C(n+1,2)} (r = `BG.rBGMR q`) converges, and G(z) = 0 implies Im z = 0 and Re z < 0. `BQ.open_question_2` gives the same for any r satisfying the hypotheses above. The Lean proof follows Sections 2–3 with two changes that avoid Rolle's theorem, root multiplicities and Hurwitz's theorem:

* The multiplier (1 + γk) keeps "positive coefficients and no zeros off the real axis": factor p over ℂ, and the imaginary part of Σ z/(z − r) has the sign of Im z when every root r is real and negative.
* Instead of a limit theorem for zeros, a uniform lower bound: if p has positive coefficients and only real zeros, then |p(z)|² ≥ p\_0² exp(−M(z) p\_1/p\_0) for every nonreal z, with M(z) depending only on z. Write p(z) = p\_0 ∏(1 + t\_i z), t\_i > 0, Σ t\_i = p\_1/p\_0. For BGMR's iterates G\_k one has p\_0 = 1 and p\_1 = 1/q for every k, so |G\_k(z)| is bounded below uniformly in k and the limit G(z) is not 0.

The Gaussian factor e^{−ck²} is the limit of the multipliers (1 − ck²/m)^m = ∏ (1 ± √(c/m) k), and BGMR's Λ is that factor times a scaling, since q^{−C(k+1,2)} = q^{−k/2} e^{−(ln q/2)k²}. The coefficients of G\_k converge to s\_n (strong induction, a contraction with factor q^{1−C(n+1,2)} < 1), they are at most q^{−n}/n! (because convolution powers of q^{−n}/n! give 1/n!), and Tannery's theorem gives G\_k(z) → G(z). For real z ≥ 0, G\_k(z) ≥ 1.

## 7. Checks

[check.py](check.py) uses mpmath with 60 digits, q = 2 to 5, and n ≤ 40. It checks:

* R\_m ≤ m/(q(m+1)). The largest value of R\_m · q(m+1)/m is q/(q+1), at m = 1.
* Σ' / B\_n ≤ K. The largest ratios are 2.1, 3.8, 7.8 and 14.2, against K = 18, 71, 329 and 1,684.
* The iterates G\_k have only real negative zeros: degrees up to 8 for q = 2 and up to 9 for q = 3.

The zeros of a truncation of G (degree 18) are real and negative for q = 2, 3 and 5. For q = 2 the smallest is about −2.5000.

## 8. Earlier work and earlier claims

* The exact formula, the q = 2 asymptotics and the reduction of Conjecture 9.4 to (41) are BGMR's. Bhargava–Cremona–Fisher–Gajović (Proc. LMS 2022, arXiv 2101.09590, Section 1.2.4) rederive the generating-function identities.
* Shen–Van Peski, "Eigenvalues of p-adic random matrices" (arXiv 2601.06283, 2026), use BGMR's two-term Theorem 5.1 for a matrix analogue. They do not treat the third term.
* The real-zero property of (Q^{k²}) (Lemma 1) is classical (Laguerre; Pólya–Schur 1914). We found no earlier use of the multiplier-sequence closure and Newton's inequalities for this recursion.
* Searches found no earlier claim of either answer. The search covered:
  \* GitHub issues, code and READMEs, by arXiv id, authors and topic;
  \* an index of 13,000 AI-written preprint titles;
  \* collections of AI-written results;
  \* DataCite/Zenodo, deleted records included;
  \* OpenAlex title search;
  \* the 12 OpenAlex works citing the journal version. The 11 on arXiv were read and searched in full: 2601.06283, 2101.09590, 2110.03942 (Caruso's survey, Forum Math. Sigma 2022), 2101.03561, 1409.0555, 2002.07121, 2110.07854, 2211.10425, 2003.05205, 2204.03473 and 2408.10534. All use BGMR's formulas or leading asymptotics; none treats Conjecture 9.4, (41) for q > 2, or the zeros of G.
* A nearby AI-written study of splitting-type densities over local fields (asving.com, "Splitting densities of random curves on an arithmetic surface", 2026) cites BGMR but treats a different question.
* **Not read:** the published Experimental Math. version (not reachable from here; the questions are quoted from arXiv, which has a single version) and the twelfth citer, "The combinatorics of log-Coulomb gases in p-fields" (2021).

Open question 1 of BGMR (no zeros of the numerator of r\_n on the negative real axis) is not addressed.
