# Unavoidable and maximum avoidable sets of consecutive patterns in cyclic permutations

**AI-assisted proof (Claude)**

**Source.** Rupert Li, *Vincular pattern avoidance on cyclic permutations*, arXiv:2107.12353 (v2, January 2022); Enumerative Combinatorics and Applications 2:4 (2022), Article S4PP3. Two open items from Sections 6 and 7:

- **Conjecture 6.3.** For all k ≥ 1, the minimum cardinality of an unavoidable subset of S_k is (k − 1)!.
- **Question 7.3.** Are there any other maximum avoidable subsets of S_k, or are all maximum avoidable sets of the form S_k \ [π] for some π ∈ S_k?

**Results.**

- **Theorem A (proved).** Conjecture 6.3 is true. It follows in a few lines from the paper's own Proposition 7.2.
- **Theorem B (proved).** The answer to Question 7.3 is *yes, there are others*, for every k ≥ 4. The set S_k \ T_k is a maximum avoidable set that is not of the form S_k \ [π]. Here T_k is the set of the k cyclic *value* shifts of π_k = 1 3 4 ⋯ k 2.
- **Computed (not proved).** For k = 3 every maximum avoidable set is S_k \ [π]. For k = 4 there are exactly 8 maximum avoidable sets and for k = 5 exactly 26, assuming the search over lengths up to 4k finds every case. In both cases these are the S_k \ [π] (6 and 24 of them) plus the two sets from value-shift orbits that are not rotation classes.

**Partly claimed earlier.** Z. He, "Maximum cyclic avoidance beyond rotation classes" ([Zenodo 24668307](https://zenodo.org/records/24668307), 30 November 2026), states the same answer to Question 7.3 for every k ≥ 4. Zenodo deleted the record as spam on 18 December. We read the statement in the [paper](https://github.com/eli3360593302-hue/published-preprints/blob/main/papers/c2-1331/v1.0/Maximum%20cyclic%20avoidance%20beyond%20rotation%20classes.pdf), not its proof. It does not mention Conjecture 6.3. The proofs here were found separately and are checked in Lean. We found no earlier claim of Conjecture 6.3. The published version of the paper lists both items as open.

## Setting (as in the paper)

A cyclic permutation [σ] of [n] is σ up to rotation of positions. A *totally vincular* pattern π ∈ S_k occurs in [σ] when some k cyclically consecutive entries of σ are order-isomorphic to π. We call these k entries a *window*. A set Π ⊆ S_k is *unavoidable* if |Av_n[Π]| = 0 for all sufficiently large n. Otherwise Π is *avoidable*, meaning some cyclic permutation of length n avoids Π for infinitely many n. For π ∈ S_k, [π] denotes the k patterns π_iπ_{i+1}⋯π_kπ_1⋯π_{i−1}, the position rotations of π.

Facts from the paper that we use:

- **Theorem 6.1.** Π_{i,k} = {π ∈ S_k : π_i = 1} is unavoidable and has (k − 1)! elements. So is its complement-image Π^c_{i,k} = {π : π_i = k}.
- **Proposition 7.2.** For every π ∈ S_k, S_k \ [π] is avoidable. The witness for n = mk is π repeated m times, vertically interleaved, and every window of it lies in [π].
- **Theorem 7.1.** The maximum size of an avoidable set is k! − k.

## Theorem A: Conjecture 6.3

**Theorem A.** Every unavoidable Π ⊆ S_k has |Π| ≥ (k − 1)!, with equality for Π_{i,k}.

*Proof.*

1. The k position rotations of π ∈ S_k are pairwise distinct. If a nontrivial rotation fixed π, then π would be periodic, which is impossible for distinct entries when k ≥ 2.
2. So the classes [π] partition S_k into k!/k = (k − 1)! blocks.
3. Suppose Π misses a block [π]. Then Π ⊆ S_k \ [π], and by Proposition 7.2 this set is avoided by a cyclic permutation of every length n = mk. Being avoidable passes to subsets, so Π is avoidable.
4. Hence an unavoidable Π meets every block, and |Π| ≥ (k − 1)!.
5. Theorem 6.1 gives equality. ∎

(For k = 1, 2 the statement is trivial, and the argument still applies.)

## Theorem B: Question 7.3

For a permutation τ of {0, …, k−1} (0-indexed here), call τ + s, with values taken mod k, its *value shifts*. Let

  τ_k = (0, 2, 3, …, k−1, 1),  that is, π_k = 1 3 4 ⋯ k 2 in 1-indexed form,

and let T_k = {τ_k + s mod k : 0 ≤ s < k}, which has k elements.

**Theorem B.** For k ≥ 4, S_k \ T_k is a maximum avoidable set, and T_k is not a rotation class [π]. So S_k \ T_k is a maximum avoidable set not of the form S_k \ [π].

*Proof.*

**(i) T_k is not a rotation class.**

1. A rotation class is closed under rotating positions.
2. If T_k = [ρ], then the rotation (τ_k(1), …, τ_k(k−1), τ_k(0)) lies in T_k, so it equals τ_k + s for some s.
3. Comparing entries gives τ_k(t+1) = τ_k(t) + s (mod k) for t = 0, …, k−2.
4. But τ_k(1) − τ_k(0) = 2 and τ_k(2) − τ_k(1) = 1. This needs k ≥ 4, so that τ_k(2) = 3 exists and 2 ≢ 1 mod k. Contradiction.

**(ii) A family of witnesses.**

1. Fix M ≥ k − 2 with gcd(M + 1, k − 2) = 1; for example, M = j(k − 2) for any j ≥ 1. Put n = (k − 1)M + 1 and c = M + 1.
2. Then gcd(c, n) = gcd(M + 1, (k − 1)M + 1 − (k − 1)(M + 1)) = gcd(M + 1, k − 2) = 1. So σ(i) = c·i mod n (i = 0, …, n−1) is a permutation of {0, …, n−1}.
3. There are infinitely many such n.

**(iii) Every window of σ lies in T_k.**

1. The window starting at position j has entries (a + d_t) mod n for t = 0, …, k−1, where a = σ(j) and d_t = t·c mod n.
2. For 0 ≤ t ≤ k − 2, d_t = t(M + 1). This is below n because (k − 2)(M + 1) < (k − 1)M + 1 ⇔ M > k − 3.
3. d_{k−1} = (k − 1)(M + 1) − n = k − 2.
4. Since M + 1 > k − 2, the offsets in increasing order are d_0 < d_{k−1} < d_1 < d_2 < ⋯ < d_{k−2}. So the indices t in increasing order of d_t form the list L = (0, k−1, 1, 2, …, k−2), and τ_k(t) is exactly the position of t in L.
5. Adding a and reducing mod n wraps the offsets d_t ≥ n − a, which form a final segment of L, to the bottom, and keeps their order. The others stay above them, in order.
6. So the indices of the window, in increasing order of value, form a cyclic rotation of L, and the window's pattern is t ↦ τ_k(t) − s mod k for some s, which lies in T_k.

**(iv) Conclusion.**

1. σ avoids S_k \ T_k for infinitely many n, so S_k \ T_k is avoidable.
2. Its size is k! − k, the maximum by Theorem 7.1. ∎

**Remark (where T_k comes from).**

- The same argument works for any cyclic permutation σ(i) = c·i mod n.
- Its windows are the value shifts of the permutation that ranks 0, c, 2c, …, (k−1)c mod n. Such a σ therefore always avoids a set of size k! − k (at most k distinct windows), so it gives a maximum avoidable set.
- Part (i) shows that the set is a rotation class exactly when that ranking permutation is affine, t ↦ a + bt mod k. For example, c ≈ n/2 gives a rotation class when k is odd and a new set when k is even.

## Computations

- `check_family.py` checks Theorem B for k = 4, …, 12 and 40 values of M each (210 cases). In every case σ is a permutation, the set of windows is exactly T_k, and T_k is not a rotation class. Output: `check_output.txt` (0 failures).
- `enumerate_max_avoidable.py` lists all candidate maximum avoidable sets for small k:
  - Every such T = S_k \ Π must contain one pattern with 1 in each position and one with k in each position, by Theorem 6.1 applied to Π_{i,k} and Π^c_{i,k}.
  - For each candidate T, it searches for cyclic permutations of length n, for each n from 2k to 4k, whose windows all lie in T.
  - Output (`enumerate_output.txt`):
    - k = 3: 2 sets, both rotation classes.
    - k = 4: 8 sets, of which 6 are rotation classes. The other two are T_4 = {1342, 2413, 3124, 4231} and {1324, 2431, 3142, 4213}, both value-shift orbits.
    - k = 5: 26 sets, of which 24 are rotation classes and 2 are value-shift orbits that are not rotation classes.
  - This is evidence, not proof, because avoidable means infinitely many n and the search stops at 4k.

**Conjecture (ours, from the data above).** Every maximum avoidable set is S_k \ [π], or S_k \ W(c/n) where W(c/n) is the window set of some σ(i) = c·i mod n. Equivalently, the complement is a rotation class, or a value-shift orbit of a permutation ranking 0, α, …, (k−1)α mod 1.

## What is proved, computed and conjectured

- **Proved:** Theorem A (Conjecture 6.3) and Theorem B (Question 7.3 answered: yes, there are other maximum avoidable sets, for every k ≥ 4).
- **Computed:** the complete lists for k = 3, 4, 5, within the search limits stated.
- **Conjectured:** the classification above.

## Lean check

File: [CyclicPatterns.lean](CyclicPatterns.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean CyclicPatterns.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** both results in full: `conjecture_6_3`, and `question_7_3` for every k ≥ 4.
- **Assumed:** Nothing beyond Mathlib.
- **By hand only:** nothing in the two theorems. The enumerations are computer counts outside Lean.
