# The gap value r₁ is an exponent of repetition of a Sturmian word

**AI-assisted proof (Claude)**

Status: proved, using two cited facts from the source paper and from Bugeaud–Kim. Lean: **Not complete**. Everything except those two cited facts is checked in Lean (see the Lean section).

## Question

For an infinite word x, let r(n, x) be the length of the shortest prefix of x that contains two occurrences (possibly overlapping) of some word of length n. Bugeaud and Kim (Trans. AMS 2019) define the *exponent of repetition* rep(x) = liminf r(n, x)/n. They show that every Sturmian word x has 1 ≤ rep(x) ≤ r_max = √10 − 3/2.

Ohnaka and Watanabe, *A gap of the exponents of repetitions of Sturmian words* (arXiv 2003.10721, Moscow J. Combin. Number Theory 10 (2021)), prove:

- (their Theorem 0.4) with r₁ = (48 + √10)/31 = 1.65039…, no Sturmian word has r₁ < rep(x) < r_max, and r₁ is an accumulation point of rep(St);

and then write: "We do not know whether r₁ is contained in rep(St) or not."

## Result

**Theorem.** r₁ ∈ rep(St). In fact rep(x) = r₁ for every Sturmian word x of slope

θ = [0; 1, P(m₁), P(m₂), P(m₃), …], where P(m) = (2, 1, 1)^m, 2, 1, 1, 1,

with m₁ ≤ m₂ ≤ ⋯ and m_j → ∞, provided x satisfies case [2]\_k of Bugeaud–Kim's Lemma 7.2 for all k ≥ 2. Such an x exists for every such θ (Lemma A): x = 1 M₀ M₁ M₂ ⋯.

So r₁ = max(rep(St) ∖ {r_max}).

## Notation and cited facts

For θ = [0; a₁, a₂, …], q_k are the denominators of the convergents, M₀ = 0, M₁ = 0^{a₁−1}1, M_{k+1} = M_k^{a_{k+1}} M_{k−1}, and M̃_k = (M_k M_{k−1})^{−−} (the last two letters removed). The characteristic word is c_θ = lim M_k.

- **(BK1) Bugeaud–Kim Lemma 7.2 (OW Lemma 1.1).** Each Sturmian word x of slope θ satisfies, for each k ≥ 1, exactly one of three cases. Case [2]\_k is x = W_k M_{k−1} M_k M̃_k ⋯ with W_k a non-empty suffix of M_k. If [2]\_k holds, then W_{k+1} = W_k M_{k−1}.
- Write η_k = q_{k−1}/q_k, t_k = |W_k|/q_k, and
  - A_k = 1 + (1 + η_k)/(t_k + 1 + η_k),
  - B_k = 1 + (t_k + η_k)/(1 + η_k),
  - Φ_k = min(A_k, B_k).
- **(F) Formula.** If x satisfies [2]\_k for all k > K, then rep(x) = liminf_k Φ_k.
  - The upper bound is Bugeaud–Kim Lemma 7.6 (OW Lemma 1.4).
  - The lower bound is the inequality on r(m, x) in OW's proof of Proposition 4.2, taken from Bugeaud–Kim's proof of Theorem 3.4. Under [2]\_k:
    - r(m, x) ≥ m + q_k + q_{k−1} for q_k + q_{k−1} − 1 ≤ m ≤ |W_k| + q_k + q_{k−1} − 2, so on this range r(m, x)/m ≥ 1 + (q_k + q_{k−1})/(|W_k| + q_k + q_{k−1} − 2), which tends to A_k;
    - r(m, x) ≥ m + |W_k| + q_k + q_{k−1} for |W_k| + q_k + q_{k−1} − 1 ≤ m ≤ q_{k+1} + q_k − 2, so on this range r(m, x)/m ≥ 1 + (|W_k| + q_{k−1} + q_k)/(q_{k+1} + q_k − 2). Since W_{k+1} = W_k M_{k−1}, the numerator is |W_{k+1}| + q_k, and the bound is 1 + (t_{k+1} + η_{k+1})/(1 + η_{k+1}) up to O(1/q_{k+1}), which is B_{k+1}.
    - The ranges cover every large m, and the O(1/q_k) terms vanish in the liminf. So rep(x) ≥ min(liminf A_k, liminf B_k).
  - OW state both for their words x^{(n)}, but the two steps use only "[2]\_k for all large k". Under that hypothesis, t_k = η_k (t_{k−1} + η_{k−1}) for k > K (OW (2.1)).
- **(OW) OW Theorem 4.1.** Let x^{(n)} have slope [0; a₁, …, a_K, P(n), P(n), P(n), …] and satisfy [2]\_k for all k > K. Then rep(x^{(n)}) → r₁ as n → ∞. Their Proposition 4.2 gives rep(x^{(n)}) = min over the 3n + 4 phases i of the limits ζ_i, ξ_i of A_k and B_k along k ≡ i mod (3n + 4).

## Proof

**Lemma A (existence).** Let θ be irrational, K ≥ 1, and W a non-empty suffix of M_K. Then z = W M_{K−1} M_K M_{K+1} ⋯ is a Sturmian word of slope θ, and it satisfies [2]\_k for every k ≥ K, with W_k = W M_{K−1} ⋯ M_{k−2}.

*Proof.* Let F_k = W M_{K−1} M_K ⋯ M_k. We claim F_k is a suffix of M_{k+1} M_k.
- Base case: F_K = W M_{K−1} M_K is a suffix of M_K M_{K−1} M_K, which is a suffix of M_{K+1} M_K = M_K^{a_{K+1}} M_{K−1} M_K.
- Step: if F_{k−1} is a suffix of M_k M_{k−1}, then F_k = F_{k−1} M_k is a suffix of M_k M_{k−1} M_k, which is a suffix of M_{k+1} M_k.

M_{k+1} M_k is a suffix of M_{k+2}, which is a prefix of c_θ. So every prefix of z is a factor of c_θ. Hence z lies in the Sturmian subshift of slope θ, so it is a Sturmian word of slope θ.

For the cases:
- By induction, W_k = W M_{K−1} ⋯ M_{k−2} is a non-empty suffix of M_k: W_k M_{k−1} is a suffix of M_k^{a_{k+1}} M_{k−1} = M_{k+1}.
- z = W_k M_{k−1} M_k M_{k+1} ⋯. M_{k+1} begins with M_k M_{k−1} (if a_{k+1} = 1) or with M_k M_k, which begins with M_k M_{k−1}. Either way M̃_k is a prefix of M_{k+1} M_{k+2} ⋯.
- So z has the form of case [2]\_k, and by the uniqueness in (BK1) case [2]\_k holds. ∎

(Checked by `scripts/suffix_check.py` for 300 random slopes. `scripts/direct.py` builds x = 1 M₀ M₁ ⋯ for θ of the theorem, with 3·10⁶ letters. It checks balance, computes r(n, x) exactly from a suffix array, and finds r(n, x)/n agreeing with A_k and B_k at the lengths of Lemma 7.6, to within O(1/q_k).)

**Forgetting the past.** For k > K, η_k = [0; a_k, a_{k−1}, …, a₁], and unrolling t_k = η_k(t_{k−1} + η_{k−1}) gives t_k as a sum of products of consecutive η's, plus (η_k ⋯ η_{K+1}) t_K. Since η_i η_{i−1} = q_{i−2}/q_i ≤ 1/2, two slopes whose partial quotients a_k, a_{k−1}, …, a_{k−D+1} agree have |Φ_k − Φ′_k| ≤ C 2^{−D/2}, with C depending only on an upper bound for the partial quotients (here 2). The same holds when one of the two is the bi-infinite periodic past of x^{(N)}, at the same phase; there Φ at phase p is exactly ζ_p or ξ_p, whichever is smaller.

**Alignment.** Let k lie in the block P(m_j) at phase i: a_k is the i-th digit of the block, counted from 1, and i = 0 means that a_k is the last digit of the previous block. So 0 ≤ i ≤ 3m_j + 3. (Counting from 0 instead would make the next sentence off by one: at position 3N + 4 of a block, P(N) has 1 while P(m_j) has 2 when m_j > N.) The first 3m + 3 digits of P(m) are (2, 1, 1)^{m+1}, so the first i digits of P(m_j) and P(N) agree when i ≤ 3 min(m_j, N) + 3.
- If i ≤ 3m_{j−1} + 3, take N = m_{j−1}. The last i + 3N + 4 partial quotients up to a_k agree with the periodic past of x^{(N)} at phase i: the current partial block, then the whole block P(m_{j−1}) = P(N).
- Otherwise take N = m_j. The last i > 3m_{j−1} + 3 partial quotients are a prefix of (2, 1, 1)^∞ and agree with the periodic past of x^{(N)} at phase i.
In both cases, D_k ≥ 3 m_{j−1} + 4 and N_k ≥ m_{j−1}, and both tend to ∞.

**Lower bound.** Φ_k ≥ Φ(periodic past of x^{(N_k)} at phase i) − C 2^{−D_k/2} ≥ rep(x^{(N_k)}) − C 2^{−D_k/2}, by (OW) Proposition 4.2. By (OW) Theorem 4.1 the right side tends to r₁. So liminf Φ_k ≥ r₁.

**Upper bound.** For N = m_{j−1}, let p_N be a phase where x^{(N)} attains its minimum rep(x^{(N)}) (p_N ≤ 3N + 3). Since m_j ≥ m_{j−1}, block j has a k at phase p_N, and it falls in the first alignment case. So Φ_k ≤ rep(x^{(N)}) + C 2^{−(3N+4)/2} → r₁ as j → ∞. So liminf Φ_k ≤ r₁.

By (F), rep(x) = r₁. ∎

## Lean

The `lean/` folder is a Lake project (Mathlib v4.36.0, 3 files, 726 lines; run `lake exe cache get`, `lake build`, then `lake env lean Check.lean`). It uses only the standard axioms (propext, Classical.choice, Quot.sound), and it has no `sorry`.

Headline: `SR.rep_eq_r1 : HypF → HypOW → rep (xw aour) = r1`.

Definitions, all from scratch:
- `M a k`: the blocks M_k, with M₀ = 0, M₁ = 0^{a₁−1}1 and M_{k+1} = M_k^{a_{k+1}} M_{k−1}.
- `IsSturmian a x`: every factor of x is a factor of some M_k.
- `Case2 a x k w`: w is a non-empty suffix of M_k, and w M_{k−1} M_k M̃_k is a prefix of x.
- `r n x`: the least m such that x_0 ⋯ x_{m−1} contains two occurrences of some word of length n.
- `rep x = liminf r(n, x)/n`.
- `r1 = (48 + √10)/31`.
- `aour`: the slope [0; 1, P(1), P(2), P(3), …], that is, m_j = j.
- `aper N`: OW's slope [0; 1, P(N), P(N), …].
- `xw a`: the word M₁ M₀ M₁ M₂ ⋯.

The two hypotheses are exactly the cited facts:
- `HypF`: (F) for every Sturmian word with bounded partial quotients that is in case [2]\_k for all k > K. It says rep(x) = liminf min(A_k, B_k), with η_k = q_{k−1}/q_k and t_k = |W_k|/q_k.
- `HypOW`: OW Theorem 4.1 with Proposition 4.2, for K = 1 and a₁ = 1. It says rep(x^{(N)}) → r₁, where x^{(N)} = `xw (aper N)`.

Proved in Lean:
- Lemma A: `SR.lemmaA` (case [2]\_k for every k ≥ 2, with W_k = F_{k−2}) and `SR.sturmian`. Both hold for any partial quotients that are at least 1.
- Forgetting the past: `SR.forget`. If D partial quotients agree, then |Φ_k − Φ′_{k′}| ≤ 200 (D+2)(3/4)^D.
- The alignments for the two bounds: `SR.align_up` and `SR.align_low`.
- The liminf argument: `SR.rep_eq_r1`.

Not in Lean:
- (F), which is Bugeaud–Kim's Lemma 7.6 together with the lower bound on r(m, x).
- OW's computation of lim rep(x^{(N)}) = r₁.

## Computed checks (not part of the proof)

- `scripts/exact.py` evaluates Φ_k exactly (50 digits, exact |W_k|) for x = 1 M₀ M₁ ⋯ with blocks m = 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 25, 30. The minimum of Φ over block P(m) is below r₁, and r₁ − min is 9.97·10⁻⁶, 1.60·10⁻⁶, 2.60·10⁻⁷, 4.22·10⁻⁸, 1.11·10⁻⁹, 2.93·10⁻¹¹, 7.71·10⁻¹³, 3.29·10⁻¹⁵, 3.71·10⁻¹⁹, 4.17·10⁻²³, 4.69·10⁻²⁷ for m = 3, …, 30. So the block minima rise to r₁, as the proof says.
- For the periodic words x^{(n)}, the same script style (`scripts/phi.py per`) reproduces values approaching r₁ from below (n = 1: 1.6500143, n = 11: r₁ − 4.7·10⁻¹²), matching OW's Theorem 4.1.
- `scripts/direct.py` (see Lemma A) compares r(n, x)/n computed from the word itself with the formula, up to n ≈ 10⁶.

## Earlier claims

- We found no earlier answer to Ohnaka and Watanabe's question (searched 1 January 2027).
- D. Sim, *The spectrum of the exponents of repetition* (arXiv 2106.11628, 2021), says in its introduction that Ohnaka and Watanabe "discovered the second largest value r₁ of rep(St)". It gives no proof that r₁ is attained, and Ohnaka and Watanabe's last arXiv version (v3, June 2021) still asks whether r₁ ∈ rep(St). Sim's own results are about the set of values at a fixed slope (its minimum for bounded partial quotients, and the golden-ratio slope), which do not settle the question.
- Searched: the OpenAlex citers of Ohnaka–Watanabe, of Sim and of Bugeaud–Kim (31 works); later arXiv papers by Ohnaka, Watanabe, Sim and D. H. Kim (including Bugeaud–Kim arXiv 2510.02059 and Bugeaud–Kaneko–Kim arXiv 2510.17177 on irrationality exponents, and Watanabe's withdrawn arXiv 2201.06689); GitHub issue, README and code searches; the public collections of AI-written results we know of; Z. He's preprint index; DataCite.

## Rerunning the checks

In `scripts/` (needs mpmath; `direct.py` also needs numpy and pydivsufsort):
- `python3 exact.py 2 3 4 5 6 8 10 12 15 20 25 30` gives the block minima of Φ listed above.
- `python3 phi.py per 1 2 3 4 5 6 7 8 9 10 11` gives the values for OW's periodic words.
- `python3 suffix_check.py` checks Lemma A on random slopes.
- `python3 direct.py LIMIT m1 m2 …` computes r(n, x)/n from the word itself.
