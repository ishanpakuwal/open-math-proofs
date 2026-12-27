# The asymptotic value of the single-exclusion number S(n, n − k − 1) for fixed k

**AI-assisted proof (Claude)**

## The question

Han, Siegel and Roth, "Single-exclusion number and the stopping redundancy of MDS codes" (IEEE Trans. Inform. Theory 55(9), 2009; arXiv 0712.2857), Section V, ask:

> "what is the asymptotic value of S(n, n − k − 1) for a fixed k? (Is it asymptotic to (1/k)·C(n, k)?) And how does S(n, t) compare with T(n, t + 1, t) in general? (Do they differ by at most a constant factor?)"

S(n, t) is the single-exclusion number: the fewest t-subsets B of an n-set such that every i-subset T, 1 ≤ i ≤ t + 1, has |T ∖ B| = 1 for one of them. T(n, t + 1, t) is the Turán number.

This is the third part of one story with the companion write-ups [mds-stopping-redundancy](../mds-stopping-redundancy/writeup.md) (Schwartz–Vardy) and [han-siegel-stopping-redundancy-conjecture](../han-siegel-stopping-redundancy-conjecture/writeup.md). By the second (Lean-checked; the same statement was proved earlier by hand by Yang-Guang Yang, GitHub [information-and-coding-01](https://github.com/yangyangguang1991-tech/information-and-coding-01), entry IC-01-C01, repository created 18 December 2026), S(n, n − k − 1) is exactly the stopping redundancy of every [n, k] MDS code with 1 ≤ k < n.

What was known before:
- S(n, n − 2) = n − 1, the case k = 1.
- For fixed k, Han–Siegel–Roth proved C(n, k)/(k + 1/2)·(1 − o(1)) ≤ S(n, n − k − 1) ≤ (2/(k + 1) + o(1))·C(n, k).
- For k = 2, Han–Siegel (2007) proved the upper bound ⌈n/2⌉⌊n/2⌋ − 1.

## Result

**Theorem.** For every fixed k ≥ 2, as n → ∞,

  S(n, n − k − 1) = (2/(2k + 1) + o(1))·C(n, k).

Moreover, S(n, n − k − 1) ≥ 2·C(n, k)/(2k + 1) exactly, for all n ≥ k + 2.

**Consequences.**
1. "Is it asymptotic to (1/k)·C(n, k)?" The answer is no for every k ≥ 2: the constant is 2/(2k + 1). For k = 1 the value is n − 1, so the guess holds there.
2. The stopping redundancy of every [n, k] MDS code, for fixed k ≥ 2, is (2/(2k + 1) + o(1))·C(n, k).
3. For fixed k, T(n, n − k, n − k − 1) ∼ C(n, k)/(k + 1) (Rödl; quoted by Han–Siegel–Roth). Hence S/T → (2k + 2)/(2k + 1) for fixed k ≥ 2. Han–Siegel–Roth showed that this ratio is bounded away from 1, and the theorem gives its limit. This settles their second question only in the fixed-k range. For k = 1 the limit is 2.

**Computed (not needed for the theorem):** for k = 2, S(n, n − 3) equals the lower bound ⌈n(n − 1)/5⌉ for n = 6, 7, 8 (exact MaxSAT) and for n = 11 and 21 (explicit cyclic systems).

## Reformulation

Take complements: A = [n] ∖ B is a (k + 1)-set, and U = [n] ∖ T. Then |T ∖ B| = 1 becomes |A ∩ U| = k, and 1 ≤ |T| ≤ n − k becomes k ≤ |U| ≤ n − 1. So S(n, n − k − 1) is the least size of a family F of (k + 1)-sets, called blocks, with this property:

(∗) every U ⊆ [n] with k ≤ |U| ≤ n − 1 contains exactly k points of some block.

Call U *closed* if, whenever k points of a block lie in U, the whole block does. Then (∗) says that no U with k ≤ |U| ≤ n − 1 is closed. Equivalently, the closure of every k-set is [n].

## Lower bound: |F| ≥ C(n, k)/(k + 1/2) when n ≥ k + 2

1. Taking U to be a k-set X shows that X lies in some block. So every k-set is covered.
2. Taking U = B for a block B (allowed, since k + 1 ≤ n − 1) shows that some other block meets B in exactly k points. So every block contains a k-set that is covered at least twice.

Let a be the number of k-sets covered exactly once. Let m be the number of (k-set, block) incidences at k-sets covered at least twice. Then:
- (k + 1)|F| = a + m;
- m ≥ |F|, by point 2;
- at most m/2 k-sets are covered at least twice.

Therefore C(n, k) ≤ a + m/2 = (k + 1)|F| − m/2 ≤ (k + 1/2)|F|. ∎

For k = 2 this gives ⌈n(n − 1)/5⌉. It is slightly stronger than Han–Siegel–Roth's Theorem 12, C(n, k)/(k + (k + 1)/n + 1/2).

Equality forces the blocks to come in pairs S ∪ {c}, S ∪ {d} with |S| = k. Call such a pair a **diamond** on the k + 2 points S ∪ {c, d}. It covers 2k + 1 distinct k-sets:
- S, covered twice;
- (S ∖ {s}) ∪ {c} for each s ∈ S;
- (S ∖ {s}) ∪ {d} for each s ∈ S.

If one of these k-sets lies in a closed set U, then all k + 2 points do. S forces c and d. (S ∖ {s}) ∪ {c} forces s, hence all of S, hence d.

## Upper bound: |F| ≤ (2/(2k + 1) + o(1))·C(n, k) for fixed k ≥ 2

Fix ε > 0 and a small δ > 0. Let N = C(n, k), with n large.

**Step 1: a random sparse diamond hypergraph.** Let H be the hypergraph whose vertices are the k-sets of [n] and whose edges are the diamonds, each viewed as its 2k + 1 k-sets.
- By symmetry H is exactly regular. Every k-set lies in D₀ = C(n − k, 2) + k(n − k)(n − k − 1) diamonds.
- Two k-sets lie in a common diamond only if their union has k + 1 or k + 2 points. They then share O(n) or O(1) diamonds.

Keep each diamond independently with probability p = n^(−2+δ), giving H_p. With high probability:
- every degree in H_p is D ± D^0.6, where D = p·D₀ ≈ (k + 1/2)·n^δ (Chernoff);
- every codegree is at most a constant K = K(k, δ). There are O(n^(k+1)) pairs of k-sets whose union has k + 1 points, and each has codegree at least K with probability O((n·p)^K) = O(n^(−(1−δ)K)).

**Step 2: a near-perfect packing.** H_p is (2k + 1)-uniform with 2k + 1 ≥ 5, (D ± K·D^0.6)-regular, with codegree at most K, and D = n^δ ≥ exp(log^μ N). Theorem 7.1's codegree bound C is the constant K here, so C ≤ D^(1−γ) holds for large n. So Theorem 7.1 applies. This is Theorem 7.1 of Kang, Kühn, Methuku and Osthus, "New bounds on the size of nearly perfect matchings in almost regular hypergraphs", J. London Math. Soc. 2023, arXiv 2010.04183, used with V = {V(H)} and ε = 0.6 < 1 − 1/(2k). It gives a matching 𝒟 ⊆ H_p, that is, a set of diamonds with no k-set in common, that misses at most N·(D/K)^(−1/(2k)) = O(n^(k − c)) k-sets, for some c = c(k, δ) > 0. Earlier theorems of Alon–Kim–Spencer, Kostochka–Rödl and Vu give the same kind of bound. 𝒟 contributes 2|𝒟| ≤ 2N/(2k + 1) blocks.

**Step 3: random blocks for large sets.** Let R contain each (k + 1)-set independently with probability q = ε(k + 1)!/n, so that |R| ≤ 2ε·n^k with high probability. Let L = (C·log n/ε)^(1/(k−1)) for a large constant C.
- **L < u = |U| ≤ n/2.** There are C(u, k)(n − u) blocks with exactly k points in U. So R contains none of them with probability at most exp(−q·C(u, k)·n/2) ≤ exp(−ε(k + 1)·u^k/4). This is far below n^(−2u), because u^(k−1) > L^(k−1) ≫ log n/ε. (This step uses k ≥ 2.)
- **n/2 < u ≤ n − 1, with w = n − u.** The probability is at most exp(−c'·ε·n^(k−1)·w), far below n^(−2w).

There are at most n^min(u, w) sets of each size. A union bound then shows that, with high probability, R leaves no closed U with L < |U| ≤ n − 1.

**Step 4: small closed sets made of diamonds.** Let U be closed for 𝒟 with k ≤ u ≤ L, and suppose 𝒟 covers every k-subset of U. Then every diamond of 𝒟 that has a k-set inside U lies inside U. So the k-subsets of U split into j = C(u, k)/(2k + 1) distinct diamonds of H_p, each present independently with probability p. The expected number of such U is therefore at most

  Σ_u n^u · (u^(k+2))^j · n^(−(2−δ)j).

- **u = k and u = k + 1** are impossible, because then C(u, k) < 2k + 1.
- **u = k + s with s ≥ 2.** Here C(u, k) ≥ C(k + s, 2), and (k + s)(k + s − 1) − s(2k + 1) = k² − k + s² − 2s > 0. So u − 2C(u, k)/(2k + 1) < k − c₁ for one constant c₁ > 0 valid for all such u, since the left side tends to −∞ as s grows. For small δ the same holds with 2 − δ in place of 2. (This step uses k ≥ 2. For k = 1 and s = 2 the margin is 0, which is exactly where k = 1 differs.)
- The factor (u^(k+2))^j = exp(O(u^k·log L)) is negligible against n^(−(2−δ)j) for u ≤ L.

So the expected number of such U is O(n^(k − c₁/2)). By Markov's inequality, with probability at least 1/2 there are O(n^(k − c₁/3)) of them. For example, when k = 2, u = 5 contributes n^(1+2δ), u = 6 contributes n^(3δ), and larger u contribute less.

**Step 5: fixing bad k-sets.** Call a k-set bad if 𝒟 misses it. In addition, mark one k-subset of each U from Step 4 as bad. There are O(n^(k − c'')) bad k-sets. For each bad k-set X, add L + 1 blocks X ∪ {z} with distinct z. This costs O(n^(k − c'')·L) = o(n^k) blocks.

**Why F = 𝒟 ∪ R ∪ (Step 5 blocks) satisfies (∗).** Adding blocks only removes closed sets. Let U be closed with k ≤ |U| ≤ n − 1.
- If U contains a bad k-set, then U has at least k + L + 1 points, so |U| > L, and Step 3 rules U out.
- If |U| ≤ L and U contains no bad k-set, then 𝒟 covers every k-subset of U and U is closed for 𝒟. So U is one of the Step 4 sets. But each of those contains a marked bad k-set, a contradiction.
- If |U| > L, Step 3 rules U out.

All the random events hold together with positive probability, so such an F exists, with

  |F| ≤ 2N/(2k + 1) + 2ε·n^k + o(n^k).

Since ε is arbitrary, S(n, n − k − 1) ≤ (2/(2k + 1) + o(1))·C(n, k). Together with the lower bound, this proves the theorem. ∎

## Remark: an explicit bound of 4/9 for k = 2

A deterministic construction gives a weaker bound for k = 2. Start from a subsystem-free Steiner triple system (Doyen, Math. Z. 111 (1969) 289–300). Add about b/3 triples, each sharing a pair with three blocks, chosen by a Pippenger–Spencer matching on the blocks. This gives S(n, n − 3) ≤ (4/9 + o(1))·C(n, 2). The theorem above supersedes it.

## Computer checks (not part of the proofs)

The scripts are `s.py`, `cyc.py` and `check.py`; their output is in `check_output.txt`.
- **Exact values for k = 2,** by MaxSAT over all triple families: S(5, 2) = 5, S(6, 3) = 6, S(7, 4) = 9, S(8, 5) = 12. For n = 6, 7, 8 these equal ⌈n(n − 1)/5⌉. Han–Siegel's upper bound gives 8, 11 and 15 here.
- **Cyclic diamond systems.** On Z_11, take the base diamond (0, 10, 2, 6), that is, the triples {0, 10, 2} and {0, 10, 6}, and all their translates. On Z_21, take the base diamonds (0, 13, 16, 1) and (0, 17, 15, 7) and their translates.
  - These give 22 and 84 triples, equal to n(n − 1)/5.
  - In both, every pair's closure is the whole set. For n = 11 this was also checked over all sets U.
  - So S(11, 8) = 22 and S(21, 18) = 84 exactly.
- **The 4/9 construction:** the cyclic STS(13) plus a greedy choice of extra triples gives 36 triples satisfying (∗).

## Lean

The reformulation and the exact lower bound are checked in Lean 4 (Mathlib v4.36.0); the upper bound is not formalized, because it needs the matching theorem and probabilistic estimates, which Mathlib does not have.

`lean/StoppingRedundancyMDS.lean` (1,777 lines) extends the companion file with:
- `se_lower`: if every block has k + 1 points and property (∗) holds, with n ≥ k + 2, then 2·C(n, k) ≤ (2k + 1)·|F|;
- `SV.SE_lower`: 2·C(n, k) ≤ (2k + 1)·S(n, n − k − 1) for n ≥ k + 2, with S defined exactly as Han–Siegel do (this includes the complement step);
- `SV.stopRed_lower`: for every linear [n, k] MDS code with 1 ≤ k and k + 2 ≤ n, 2·C(n, k) ≤ (2k + 1)·ρ(C).

`#print axioms SV.stopRed_lower` reports only `propext`, `Classical.choice` and `Quot.sound`.

## Earlier claims

Searches of the web and arXiv for "single-exclusion number", "S(n, n−k−1)", "stopping redundancy MDS asymptotic" and "Han Siegel Roth fixed k" found nothing beyond Han–Siegel (2007) and Han–Siegel–Roth (2009). Both leave the fixed-k asymptotics open. A later search (GitHub, Zenodo and DataCite, deleted records included) found no claim of the fixed-k result. Related claims: Yang-Guang Yang (GitHub [information-and-coding-01](https://github.com/yangyangguang1991-tech/information-and-coding-01), entry IC-01-C01, 18 December 2026) proved ρ(C) = S(n, d − 2) by hand before our Lean proof, and [Destopirow/open-math-notes](https://github.com/Destopirow/open-math-notes) (folder mds-stopping-redundancy-turan-repair) claims S(n, t) ∼ T(n, t + 1, t) as n − t → ∞, explicitly not for bounded k. We have not checked that proof.

## Status

- **Proved by hand, not in Lean:** S(n, n − k − 1) ∼ 2·C(n, k)/(2k + 1) for every fixed k ≥ 2. This answers Han–Siegel–Roth's fixed-k question (their guess of 1/k is wrong for k ≥ 2) and gives S/T → (2k + 2)/(2k + 1).
- **Proved and checked in Lean:** the exact lower bound 2·C(n, k)/(2k + 1) for n ≥ k + 2, for S and for the stopping redundancy of MDS codes.
- **Computed:** for k = 2, equality with ⌈n(n − 1)/5⌉ at n = 6, 7, 8, 11, 21.
- **Open:** exact values in general, and how S(n, t) compares with T(n, t + 1, t) when n − t is not fixed. [Destopirow/open-math-notes](https://github.com/Destopirow/open-math-notes) claims S ∼ T when n − t → ∞; we have not checked that claim.
