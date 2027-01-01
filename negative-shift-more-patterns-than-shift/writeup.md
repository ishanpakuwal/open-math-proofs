# The negative k-shift has at least as many allowed patterns as the k-shift

**AI-assisted proof (Claude)**

## The question

For an integer k ≥ 2, the k-shift Σ_k and the negative k-shift Σ_{−k} are the maps x ↦ kx mod 1 and x ↦ −kx mod 1 on [0,1). Equivalently, they are the shift on infinite words over {0,…,k−1}, ordered lexicographically or by the alternating lexicographic order. A permutation π ∈ S_n is an *allowed pattern* of a map f if some orbit x, f(x), …, f^{n−1}(x) is ordered like π. Allow_n(f) is the set of allowed patterns of length n.

Archer ([arXiv:1506.03464](https://arxiv.org/abs/1506.03464), Discrete Appl. Math. 2016, Conjecture 3.11) conjectured the following. Elizalde and Moore restate it as Conjecture 7.4 in [arXiv:1711.05213](https://arxiv.org/abs/1711.05213) (v2, 31 Dec 2018; Discrete Appl. Math. 277 (2020)). For every n ≥ 3 and every signature σ ∈ {+,−}^k with k ≥ 2 and σ ≠ −^k,

  |Allow_n(Σ_σ)| ≤ |Allow_n(Σ_k)| ≤ |Allow_n(Σ_{−k})|.

Elizalde and Moore prove it for k = 2 and say it is open for k ≥ 3.

## Result

**Theorem.** For all n ≥ 3 and k ≥ 2, |Allow_n(Σ_k)| ≤ |Allow_n(Σ_{−k})|. The inequality is strict for 2 ≤ k ≤ n−2, and both sides equal n! for k ≥ n−1.

This is the right-hand inequality of the conjecture. The left-hand inequality is treated in the companion result [signed-shift-fewer-patterns-three-letters](../signed-shift-fewer-patterns-three-letters/writeup.md): it holds for k = 3 and k = 4 and every n, and for every k once n ≥ k(2 ln k + 8), so the whole conjecture holds for k = 3 and k = 4. In general it is still open.

The proof takes the exact counts of both sets from the literature: Elizalde, SIAM J. Discrete Math. 2009, restated as Theorem 6.9 of 1711.05213, for Σ_k; Lemma 6.7 and Theorem 6.8 of 1711.05213 for Σ_{−k}. The counts were also recomputed independently. Enumerating all words of length n−1+L (L = 7 to 15) gives exactly the formula values for n ≤ 8 and k ≤ 4, where feasible (scripts/chk.c).

## Notation

- A(m,j) is the Eulerian number: the number of permutations of [m] with j−1 descents (1 ≤ j ≤ m), and A(m,j) = 0 otherwise. A_m(x) = Σ_j A(m,j) x^j, so Σ_{j≥1} j^m x^j = A_m(x)/(1−x)^{m+1}.
- The recurrence A(m+1,ℓ) = ℓ A(m,ℓ) + (m+2−ℓ) A(m,ℓ−1) holds, and so does the symmetry A(m,j) = A(m,m+1−j).
- ψ_j(c) = Σ_{d|c} μ(d) j^{c/d} is the number of primitive words of length c over j letters.
- D_n(x) = Σ_k (|Allow_n(Σ_{−k})| − |Allow_n(Σ_k)|) x^k.

## Step 1: an exact formula for the difference

Let b(n,k) and b′(n,k) count the π with N(π) = k for the negative and positive shift. Theorems 6.8 and 6.9 of 1711.05213 give

- Σ_k b(n,k) x^k = (1−x)^n Σ_k p(n,k) x^k,
- Σ_k b′(n,k) x^k = (1−x)^n Σ_k I_n(Σ_k) x^k.

Here I_n(Σ_k) = a(n,k) + (k−2)k^{n−2}, and p(n,k) is given in Lemma 6.7. The a(n,k) terms cancel in P(k) = p(n,k) − I_n(Σ_k), and the rest simplifies to

P(k) = 2k^{n−2} − 2k^{n−3} − 2 Σ_{j<k} j^{n−3} − 2 Σ_{c odd ≥ 3} Σ_{j<k} C(c+k−j−2, k−j) j^{n−2c−1} ψ_j(c).

(The c = 1 term of Lemma 6.7 vanishes, because C(k−j−1, k−j) = 0 for j < k.) Both counts of allowed patterns are partial sums in k, so D_n(x) = (1−x)^{n−1} Σ_k P(k) x^k. Summing the series, with Σ_{t≥1} C(c−2+t, t) x^t = (1−x)^{1−c} − 1, gives

**(1)** D_n(x) = 2[A_{n−2}(x) − A_{n−3}(x)] − 2 Σ_{c odd, 3 ≤ c ≤ (n−1)/2} [1 − (1−x)^{c−1}] Q_{n,c}(x),

where Q_{n,c}(x) = (1−x)^{n−c} Σ_{j≥1} ψ_j(c) j^{n−2c−1} x^j = Σ_{d|c} μ(d) A_{n−2c−1+c/d}(x) (1−x)^{c−c/d}.

This is pure algebra. It was also compared coefficient by coefficient with the paper's formulas for 4 ≤ n ≤ 25 (scripts/d.py).

## Step 2: what Q_{n,c} counts

Let N = n−c−1. Then

**(2)** Q_{n,c}(x) = c · Σ_w x^{des(w)+1},

where w runs over the permutations of [N] whose subword on the values 1,…,c is, once standardised, a c-cycle in one-line notation.

*Proof.* Gessel and Reutenauer (JCTA 1993) showed that Σ_{σ an n-cycle} F_{Des σ} is the Lyndon symmetric function. Its principal specialisation at j ones is ψ_j(c)/c, and p_1^r specialises to j^r. The product F_{Des σ} F_{Des τ̄}, where τ̄ is τ ∈ S_r on the letters c+1,…,c+r, is the sum of F_{Des w} over the shuffles w of σ and τ̄. Finally, Σ_j ps_j(F_{D,N}) x^j = x^{|D|+1}/(1−x)^{N+1}, and N+1 = n−c. ∎

(2) was checked against (1) for (n,c) = (8,3), (9,3), (10,3), (11,5), (12,5) (scripts/verify.py, part 1). Three facts follow.

- Q_{n,c} has non-negative coefficients.
- Q_{n,c}[j] ≤ c·A(N,j).
- Q_{n,c}[j] = 0 unless 2 ≤ j ≤ N−1. The identity and the decreasing permutation do not restrict to a c-cycle when c ≥ 3.

**An elementary proof of the three facts (used in the Lean proof).** Write Q_{n,c} = Q^{(r)} with r = n−2c−1, so that Q^{(r)}(x) = (1−x)^{c+r+1} Σ_j ψ_j(c) j^r x^j. Its coefficients satisfy the Eulerian recurrence Q^{(r+1)}[k+1] = (k+1)Q^{(r)}[k+1] + (c+r+1−k)Q^{(r)}[k], so the three facts for every r follow from the case r = 0, with A(c,j) in place of A(N,j) (the factors are the same as those of the Eulerian numbers, and are non-negative on the support). For r = 0, Worpitzky's identity gives Q^{(0)}(x) = Σ_{d|c} μ(d) A_m(x)(1−x)^{c−m} with m = c/d, where A_m(x) = Σ_i A(m,i)x^i.

- Support: for j ≥ c the coefficient is Σ_{d|c} μ(d)·[j = c]·(−1)^{c−m}, and c−m is even because c and m are odd, so it is Σ_{d|c} μ(d) = 0. For j = 0 and j = 1 it is 0 and Σ_{d|c} μ(d) = 0.
- Bounds for 2 ≤ j ≤ c−1: the d = 1 term is A(c,j). For d ≥ 3 put s = c−m ≥ 2c/3. The coefficient of x^j in A_m(x)(1−x)^s has absolute value at most Σ_i C(s,j−i)A(m,i). By the path lemma of Step 3, C(s,t)A(m,i)·2^s ≤ A(c,i+t) for 2 ≤ i ≤ m−1. For i = 1 start the path at (m+1,2), where A(m+1,2) ≥ 2, and use t·C(s,t) = s·C(s−1,t−1); for i = m start at (m+1,m), where A(m+1,m) ≥ 2, and use (s−t)·C(s,t) = s·C(s−1,t). (For m = 1 start at (3,2), where A(3,2) = 4.) For m ≥ 3 each of the at most c terms is then at most s/2^s·A(c,j), and for m = 1 the single term is at most s²/2^s·A(c,j), so each d contributes at most c²/2^{c−⌊c/3⌋}·A(c,j), and all d ≥ 3 together at most c³/2^{c−⌊c/3⌋}·A(c,j) ≤ A(c,j) for c ≥ 22. Hence 0 ≤ Q^{(0)}[j] ≤ 2A(c,j) ≤ c·A(c,j). For c ≤ 21 the two inequalities are checked by exact computation.

## Step 3: the correction is small

Let M[k] = A(n−2,k) − A(n−3,k) be the coefficient of the main term divided by 2. The coefficient of x^k in [1 − (1−x)^{c−1}] Q_{n,c} is Σ_{i=1}^{c−1} (−1)^{i+1} C(c−1,i) Q_{n,c}[k−i]. This is at most the sum over odd i alone, which runs over 1 ≤ i ≤ c−2. So, by (1),

D_n[k] ≥ 2 ( M[k] − R[k] ),  where R[k] = Σ_{c odd ≥ 3} Σ_{i odd ≤ c−2} c·C(c−1,i)·A(N, k−i), with N = n−c−1 and only terms having 2 ≤ k−i ≤ N−1.

**Path lemma.** Suppose 2 ≤ j ≤ m−1 and 0 ≤ t ≤ s. Then A(m+s, j+t) ≥ C(s,t)·2^s·A(m,j).

*Proof.* Expand A(m+s, j+t) with the recurrence s times. All terms are non-negative, so it is at least A(m,j) times the sum, over the C(s,t) step sequences with t "raise" steps and s−t "keep" steps, of the product of the factors along each sequence. A keep step at index ℓ contributes ℓ ≥ j ≥ 2. A raise step from level m′ to index ℓ contributes m′+2−ℓ. The gap between level and index never decreases along the way: a keep step raises it by 1 and a raise step leaves it unchanged. So that factor is at least m−j+1 ≥ 2. ∎

*Small k−1 side.* By the recurrence, M[k] = (k−1)A(n−3,k) + (n−1−k)A(n−3,k−1) ≥ (n−1−k)A(n−3,k−1). Apply the lemma with m = N, j = k−i, s = c−2, t = i−1:

  c·C(c−1,i)·A(N,k−i) ≤ [c(c−1)/(i·2^{c−2})]·A(n−3,k−1).

Hence R[k] ≤ K_b·M[k]/(n−1−k), where K_b = Σ_{c odd ≥ 3} Σ_{i odd ≤ c−2} c(c−1)/(i·2^{c−2}) = 9.8905… < 10.

*Large k side.* Put s = n−1−k. By symmetry, M[k] ≥ (k−1)A(n−3,k) = (n−2−s)A(n−3,s−1). Also A(N,k−i) = A(N, s−i′) with i′ = c−1−i, which is odd (c and i are both odd), 1 ≤ i′ ≤ c−2, and 2 ≤ s−i′ ≤ N−1. Apply the lemma with m = N, j = s−i′, s = c−2, t = i′−1:

  R[k] ≤ K_t·M[k]/(n−2−s),  where K_t = Σ_{c odd ≥ 3} Σ_{i′ odd ≤ c−2} c(c−1)/(i′·2^{c−2}) = K_b = 9.8905… < 10.

(Both constants were summed exactly to c = 199. The tail beyond is below 10^{−50}.)

*Conclusion for n ≥ 21.*

- If k ≤ n−11, then n−1−k ≥ 10 > K_b, so R[k] < M[k].
- If k ≥ n−10, then s ≤ 9 and n−2−s ≥ n−11 ≥ 10 > K_t, so again R[k] < M[k].

Hence D_n[k] > 0 for 2 ≤ k ≤ n−2 whenever M[k] > 0, and M[k] ≥ (n−1−k)A(n−3,k−1) > 0 there. For k ≥ n−1, R[k] = 0: every term needs k−i ≤ N−1 ≤ n−5. So D_n[k] ≥ 2M[k] = 0 there, and in fact both counts are n!. For k = 1 there is nothing to prove.

*n ≤ 20.* Formula (1) was evaluated exactly for 4 ≤ n ≤ 40. All coefficients are ≥ 0, they are > 0 for 2 ≤ k ≤ n−2, and D_n[n−2] = 2. For n = 3 the two counts are 6 and 6 (k ≥ 2). The inequality R[k] ≤ M[k] was also checked directly for 15 ≤ n ≤ 80 (scripts/verify.py, parts 2 and 3). ∎

## Remarks

- The bound is far from tight. For n ≥ 20 the correction is under 3% of the main term at every k. The smallest difference, exactly 2 patterns (D_n[n−2] = 2), occurs at k = n−2. There the counts are n!−6 and n!−4, matching the 6 and 4 smallest forbidden patterns of the two shifts (1711.05213, Corollary 5.5).
- A per-permutation view (not needed for the proof): N_+(π) = 1 + des(π̂⋆) + ε_+ and N_−(π) = 1 + asc(π̂⋆) + ε_−. The inequality says that the descent number of π̂⋆ is skewed upward. Refined by the value of π_n it still holds pointwise for n ≥ 6 (checked n ≤ 9).
- Possible misprint in 1711.05213 (arXiv v2; the journal text before Section 7 was not read). In Lemma 5.2 / Definition of "collapsed", the case with x and y exchanged needs the opposite sign in π_{x+j} − π_{y+j} = (−1)^j. With the sign as printed, a brute-force count of N(π) does not reproduce Table 1. With the flipped sign it does (scripts/bf.py, `collapsed2(p,-1)`). The enumeration formulas used above agree with the direct word enumeration, so the proof does not depend on this.

## Lean

Status: **Not complete**. First, the paper's counting theorems are cited input. The counts b_−(n,k) and b_+(n,k) are entered as definitions taken from 1711.05213 (Lemma 6.7 and Theorems 6.8 and 6.9: the functions a, I_n, p and b in the file). Lean does not check that these formulas count allowed patterns. Second, Lean covers only the inequality for n ≥ 4; n = 3 and the strictness for 2 ≤ k ≤ n−2 are in the hand proof and computation. Everything else described below is checked.

lean/Shift.lean (one file, `import Mathlib`, Lean 4.36 / Mathlib v4.36.0, 1,304 lines) compiles with no `sorry`, and its headline theorems use only the standard axioms (propext, Classical.choice, Quot.sound). It checks identity (1), the elementary proof of the three facts in Step 2 (reduction to one cycle, the Möbius support argument, the path-lemma bounds for c ≥ 22, and an exact kernel computation for c ≤ 21), and the bound of Step 3.

Headline theorems:

- `SS.right_half_all`: Σ_{2≤j≤k} b_+(n,j) ≤ Σ_{2≤j≤k} b_−(n,j), that is |Allow_n(Σ_k)| ≤ |Allow_n(Σ_{−k})|, for all n ≥ 4 and k ≥ 2, from the paper's formulas.
- `SS.identity`: identity (1), Σ_{2≤j≤k} (b_−(n,j) − b_+(n,j)) = [x^k] D_n(x).
- `SS.core_all`: 0 ≤ Q_c(j) ≤ c·A(c,j) for every odd c ≥ 3 and 2 ≤ j ≤ c−1 (`SS.core_big` for c ≥ 22, `SS.core_small_lo` and `SS.core_small_hi` by kernel computation for c ≤ 21).
- `SS.all_coeffs_nonneg` (every coefficient of D_n is ≥ 0) and `SS.small` (kernel check of n ≤ 22, k < 12).

The Lean bound in Step 3 uses cruder constants than the text (it needs n ≥ 23 and checks n ≤ 22 with k < 12 by computation). To build: put Shift.lean in a Lake project that depends on Mathlib v4.36.0 and run `lake env lean Shift.lean`.

## Earlier claims

We found no earlier proof. Searched 1 Jan 2027:

- OpenAlex citers of both arXiv ids and of both journal versions. The only citer after 2019 is an SSRN preprint, "Reconstructing Bandt–Pompe Theory in Lean" (2026). Its abstract is not available; its title is about formalisation.
- Earlier citers: Elizalde–Moore IJFCS 2018, the Archer–Elizalde–Moore FPSAC 2017 abstract (not readable from here), a 2017 Entropy paper, and a SIAM tent-map paper. All of these predate the 2018/2020 statement that the conjecture is open.
- GitHub issues and code ("signed shift", "negative shift" "allowed patterns", both arXiv ids).
- The usual claimant READMEs and Z. He's title index.
- Elizalde's research page.

- The journal version of 1711.05213 (Discrete Appl. Math. 277 (2020) 92–114), read from Section 7 on: it keeps the sentence "The following conjecture remains open for k ≥ 3."
- The arXiv source of 1711.05213 v2: its Table 1 agrees with scripts/f.py.

Not read: Katherine Moore's Dartmouth PhD thesis, *Patterns in Time Series and Dynamical Systems* (2018); only its abstract was read. The abstract gives a formula for the number of allowed patterns of the negative shift and does not mention the comparison. The 2020 journal paper, of which Moore is a co-author, still calls the conjecture open for k ≥ 3.

## Files

- scripts/f.py: the paper's formulas (a, I_n, p, b′, b); reproduces Table 1.
- scripts/d.py: checks identity (1) against the paper's formulas, 4 ≤ n ≤ 25.
- scripts/verify.py: checks (2), the bound R ≤ M for 15 ≤ n ≤ 80, and D_n ≥ 0 for n ≤ 40.
- scripts/chk.c: direct enumeration of allowed patterns from words (gcc -O2; arguments n k L sign).
- scripts/bf.py: per-permutation N_±(π) from Theorem 5.3, with the sign remark above.
- lean/Shift.lean: the Lean file described above.
