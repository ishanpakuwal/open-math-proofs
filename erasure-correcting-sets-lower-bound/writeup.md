# A better lower bound for generic (r, r−1)-erasure correcting sets (Hollmann–Tolhuizen Conjecture 5.5)

**AI-assisted proof (Claude)**

**Status: partial result.**
* Proved: F(r, r−1) ≥ 3·2^{r−3} for every r ≥ 3. The best published bound is 2^{r−2} + 1. The proof is complete in Lean 4 with Mathlib: nothing is assumed, and only the standard axioms are used.
* Computed (SAT solver, not in Lean): F(4,3) = 7, F(5,4) = 15 and F(6,5) = 31. So the conjecture F(r, r−1) = 2^{r−1} − 1 holds for r ≤ 6.
* The conjecture itself stays open for r ≥ 7.

## The problem

H. D. L. Hollmann and L. M. G. M. Tolhuizen, *On parity check collections for iterative erasure decoding that correct all correctable erasure patterns of a given size*, IEEE Trans. Inform. Theory 53 (2007); arXiv:cs/0507068.

By their Proposition 3.2, a set A ⊆ F₂^r is generic (r, m)-erasure correcting if and only if, for every r × m binary matrix M of rank m, some a ∈ A has wt(aM) = 1. F(r, m) is the least size of such a set.

* They show F(r, r) = 2^{r−1}.
* The set A_{r,r−1} (first coordinate 1, weight at most r − 1) shows F(r, r−1) ≤ 2^{r−1} − 1.
* Their **Conjecture 5.5** says F(r, r−1) = 2^{r−1} − 1.

**Earlier bounds.**
* R. Ahlswede and H. Aydinian, *On generic erasure correcting sets and related problems* (arXiv:1108.1161; IEEE Trans. Inform. Theory 2012), Corollary 2(iii): F(r, s) ≥ 2^{s−1} + r − s. For s = r − 1 this is **2^{r−2} + 1**.
* Their other bound, F(r, s) > G₁(r − ⌈s/2⌉, ⌊s/2⌋), is smaller when s = r − 1.
* We found no later improvement. Searched: papers citing both works (Yakimenka–Skachek arXiv:1804.06770 and 1410.8753, Hehn et al. arXiv:0708.0905), the JCTA 2006 and arXiv:cs/0606026 follow-ups, GitHub and Zenodo. The IEEE version of Ahlswede–Aydinian could not be read; only arXiv v1 exists.

## Notation and a reformulation

Let V = F₂^r, A ⊆ V, and B = V \ ({0} ∪ A). For k ≠ 0 put Y_k = {y ∈ B : y + k ∈ B}. Call k **good** for B if Y_k ∪ {k} spans V.

**Lemma 0.** A is generic (r, r−1)-erasure correcting if and only if no k ≠ 0 is good for B.

*Proof.* Let M be an r × (r−1) matrix of rank r − 1. Its left kernel {a : aM = 0} is {0, k} for some k ≠ 0. Each unit vector e_j has exactly two preimages, u_j and u_j + k. Both are nonzero, and k, u_1, …, u_{r−1} is a basis of V. So no a ∈ A has wt(aM) = 1 exactly when every pair {u_j, u_j + k} lies in B, that is, when every u_j lies in Y_k.

Conversely, take k ≠ 0 and vectors u_1, …, u_{r−1} ∈ Y_k such that k, u_1, …, u_{r−1} is a basis. The matrix M with left kernel {0, k} and u_j M = e_j has rank r − 1, and A misses every vector a with wt(aM) = 1.

Such u_j exist exactly when Y_k ∪ {k} spans V. ∎

(`check_bound.py` compares Lemma 0 with the definition through Proposition 3.2 for all 20,878 sets A of size 5 to 8 at r = 4; they agree.)

So Conjecture 5.5 is equivalent to: **every B ⊆ V \ {0} with |B| ≥ 2^{r−1} + 1 has a good k.**

Two simple facts:
* (F1) A set of more than 2^{j−1} − 1 nonzero vectors in a j-dimensional space spans it, because a hyperplane has only 2^{j−1} − 1 nonzero vectors.
* (F2) Let k ≠ 0 and let H′ be a hyperplane containing k. The complement V \ H′ splits into 2^{r−2} pairs {x, x + k}. So a subset of V \ H′ with no such pair has at most 2^{r−2} elements.

## Theorem

**Theorem.** Let r ≥ 3. Every B ⊆ V \ {0} with |B| ≥ 5·2^{r−3} has a good k. Hence **F(r, r−1) ≥ 3·2^{r−3}**.

*Proof.* Write n = 2^{r−3}, so |V| = 8n and every hyperplane has 4n elements.

Let H be a hyperplane with b = |B ∩ H| as large as possible, and let S = B \ H. Since b ≤ 4n − 1, we get |S| ≥ 5n − (4n − 1) ≥ 2. Pick u ≠ v in S and put k = u + v. Then k ∈ H and k ≠ 0, and u, v ∈ Y_k.

*Case b ≥ 3n.* The sets B ∩ H and (B ∩ H) + k both lie in H, which has 4n elements. So their intersection has at least 2b − 4n ≥ 2n elements. That intersection consists of nonzero vectors of H and lies inside Y_k, so by (F1) it spans H. Since u ∈ Y_k and u ∉ H, the set Y_k spans V, and k is good.

*Case b ≤ 3n − 1.* Suppose k is not good. Then Y_k ∪ {k} lies in some hyperplane H′.
* Since u ∈ Y_k and u ∉ H, we have H′ ≠ H.
* No y ∈ B \ H′ has y + k ∈ B: otherwise y ∈ Y_k ⊆ H′. So B \ H′ contains no pair {x, x + k}, and (F2) gives |B \ H′| ≤ 2n.
* By the choice of H, |B ∩ H′| ≤ b ≤ 3n − 1.

So |B| ≤ 5n − 1, a contradiction. Hence k is good.

(In this second case the argument works for any k ≠ 0. If the witness H′ equals H, then |B \ H| ≤ 2n directly.)

In both cases B has a good k. By Lemma 0, any generic set A satisfies |V \ ({0} ∪ A)| ≤ 5n − 1, that is, |A \ {0}| ≥ 8n − 1 − (5n − 1) = 3n. Whether or not 0 ∈ A, this gives |A| ≥ 3n. ∎

**Comparison.**

| r | 4 | 5 | 6 | 7 | 8 | large r |
|---|---|---|---|---|---|---|
| Ahlswede–Aydinian, 2^{r−2}+1 | 5 | 9 | 17 | 33 | 65 | ≈ 2^{r−1}/2 |
| this bound, 3·2^{r−3} | 6 | 12 | 24 | 48 | 96 | ≈ 2^{r−1}·3/4 |
| conjectured value, 2^{r−1}−1 | 7 | 15 | 31 | 63 | 127 | ≈ 2^{r−1} |

Asymptotically this raises the ratio to the conjectured value from about 1/2 to about 3/4.

## Lean proof

`lean/GenericErasureBound.lean` (409 lines, Lean 4.36.0, Mathlib v4.36.0) proves `HT.F_ge : 3 ≤ r → 3 * 2 ^ (r - 3) ≤ HT.F r`.
* `HT.IsGeneric r A` is Hollmann–Tolhuizen's Proposition 3.2 condition, word for word: every `M : Matrix (Fin r) (Fin (r - 1)) (ZMod 2)` with `M.rank = r - 1` has some `a ∈ A` with `wt (a ᵥ* M) = 1`.
* `HT.F r` is the infimum of `A.card` over generic `A`. The file also proves that `univ` is generic, so the infimum is over a nonempty set.
* Lemma 0 is proved inside the file (`matrix_of_good`): a good k gives the matrix M explicitly, through the quotient by ⟨k⟩. The counting argument is `exists_good`.
* `#print axioms HT.F_ge` shows only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`.

To rerun: put the file in a Lake project that requires Mathlib v4.36.0, then run `lake env lean GenericErasureBound.lean`.

## Exact values by computer

`sat6.py` encodes "|B| ≥ 2^{r−1} + 1 and no k is good" as follows:
* one variable per nonzero vector, saying whether it lies in B;
* for every k, a choice of hyperplane H′ ∋ k, with the clause that B \ H′ has no pair {x, x + k};
* a cardinality constraint;
* the r unit vectors forced into B. This is valid: such a B spans V, and GL(r, 2) acts transitively on bases.

Badness is monotone: if k is good for B, it is good for every superset of B. So UNSAT at |B| ≥ 2^{r−1} + 1 proves the conjecture for that r.

* r = 4: |B| ≥ 9 UNSAT, while |B| = 8 is SAT (B = H \ {0} ∪ {one point}).
* r = 5: UNSAT (well under a minute).
* r = 6: UNSAT in 2.5 minutes with CaDiCaL 1.5.3 (pysat). `sat7b.py` adds the extra valid constraints from the proof above (every hyperplane meets B in at most 3·2^{r−3} − 1 points) and also gives UNSAT for r = 5, 6.
* r = 4 was also checked exhaustively without SAT (`check_bound.py`, output in `check_bound_output.txt`).
* With the construction A_{r,r−1}: **F(4,3) = 7, F(5,4) = 15, F(6,5) = 31.**

## What is still open

The general conjecture. In the proof above, the gap between 5·2^{r−3} and 2^{r−1} + 1 is the case where H is a largest hyperplane, |B \ H| ≤ 2^{r−2} and 2^{r−2} + 1 ≤ |B ∩ H| ≤ 3·2^{r−3} − 1.

## Files

* `check_bound.py`, `check_bound_output.txt`: exhaustive check at r = 4 of Lemma 0 against Proposition 3.2, and of the threshold.
* `sat6.py`: exact SAT check of the conjecture for a given r (`python3 sat6.py 6`).
* `sat7b.py`: the same with the extra hyperplane constraints.
* `lean/`: the Lean proof of the theorem.
