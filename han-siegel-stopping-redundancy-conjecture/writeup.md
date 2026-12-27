# The stopping redundancy of an MDS code is the single-exclusion number S(n, d − 2)

**AI-assisted proof (Claude)**

## The question

Han and Siegel, "On the stopping redundancy of MDS codes", Proc. IEEE ISIT 2006, 2491–2495, Conjecture 3: if C is an MDS code of length n and minimum distance d > 1, then its stopping redundancy is ρ(C) = Γ(n, d − 2), the single-exclusion number. Han–Siegel–Roth (IEEE Trans. Inform. Theory 55(9) 2009, arXiv 0712.2857) write it S(n, d − 2) and repeat the conjecture in Section IV ("it is our belief (cf. [18]) that ρ(C) = S(n, d − 2)"). They proved it for d ≤ 5 and asymptotically when d or k is o(√n).

S(n, t) is the least number of t-subsets of an n-set such that every i-subset, 1 ≤ i ≤ t + 1, has all but exactly one of its elements inside one of the chosen t-subsets. The upper bound ρ(C) ≤ S(n, d − 2) was known: take minimum-weight dual codewords whose zero sets are the chosen t-subsets. The open part was the lower bound, that is, whether dual codewords of higher weight can ever save rows.

## Result

**Theorem.** For every linear [n, k, d] MDS code C over any finite field with 1 ≤ k ≤ n − 1 (equivalently 2 ≤ d ≤ n), ρ(C) = S(n, d − 2). (The zero code, k = 0, is degenerate and left out.)

So the Han–Siegel conjecture holds. This is the second half of one story: the companion write-up [mds-stopping-redundancy](../mds-stopping-redundancy/writeup.md) proves ρ(C) = σ(n, k) and the Schwartz–Vardy conjecture, and this write-up shows σ(n, k) = S(n, d − 2). Since S(n, d − 2) depends only on n and d, this also gives the Schwartz–Vardy conjecture again (see the companion write-up [mds-stopping-redundancy](../mds-stopping-redundancy/writeup.md)). All bounds that Han–Siegel–Roth proved for S(n, t) now hold exactly for stopping redundancy.

The proof is checked in Lean 4 with Mathlib, with nothing assumed.

## Proof

The companion result ([mds-stopping-redundancy](../mds-stopping-redundancy/writeup.md), Lean-checked) shows ρ(C) = σ(n, k). Here σ(n, k) is the least size of a family of subsets of [n], each empty or of size at least k + 1, that meets every T with 1 ≤ |T| ≤ m = n − k in exactly one element. For a set A in the family write B = [n] ∖ A for its zero set; then |A ∩ T| = |T ∖ B|. A single-exclusion system for t = m − 1 is the same thing as such a family in which every A has size exactly k + 1. So S(n, m − 1) ≥ σ(n, k). It remains to show that an optimal family can be made to have all members of size exactly k + 1.

Empty members hit nothing, so replace each by any (k + 1)-set. Then apply the following lemma until every member has size k + 1. Each application lowers the total size, so the process stops.

**Swap lemma.** Let a family singly hit every nonempty T with |T| ≤ m, and let A be a member with |A| ≥ k + 2. Then for some y ∈ A, replacing A by A ∖ {y} keeps the family singly hitting.

*Proof.* Replacing A by A ∖ {y} can only harm a set T that is hit by A alone and has A ∩ T = {y}. Call y bad if such a T_y exists. Suppose two distinct elements y, z of A are both bad, and let T = T_y ∪ T_z. Then A ∩ T = {y, z}, so |T| ≤ (n − |A|) + 2 ≤ m, and A does not hit T. So some other member D hits T, with D ∩ T = {e}. The element e lies in T_y or in T_z, say in T_y. Then D ∩ T_y = {e}, so D hits T_y, which contradicts T_y being hit by A alone. Hence at most one element of A is bad. Since |A| ≥ 2, some y ∈ A is not bad. ∎

## Lean proof

`lean/StoppingRedundancyMDS.lean` (1,626 lines; Lean 4.36.0, Mathlib v4.36.0). It contains the whole companion proof plus `SE`, `swap_lemma`, `shrink_all` and `sigma_eq_SE`, and ends with:

```lean
theorem SV.stopRed_eq_SE {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (hC : IsMDS C) (hk : 1 ≤ finrank F C) (hkn : finrank F C < n) :
    stopRed C = SE n (n - finrank F C - 1)
```

`SE n t` is defined as the least r for which there are r subsets B_i of size t such that every nonempty T with |T| ≤ t + 1 has |T ∖ B_i| = 1 for some i, which is Han–Siegel's definition. Since d = n − k + 1, the value n − k − 1 is d − 2. `#print axioms SV.stopRed_eq_SE` reports only `propext`, `Classical.choice` and `Quot.sound`.

## Computer checks (not part of the proof)

- `hsr.py` (output in `hsr_output.txt`) computes, by MaxSAT, the least family using only zero sets of size m − 1 and the least family allowing all sizes ≤ m − 1. They agree for (n, m) = (8, 6), (8, 7) and (9, 8). Earlier runs gave agreement for (5, 4), (6, 4), (7, 4), (6, 5), (7, 5), (6, 2), (7, 2) and (7, 1).
- `swap.py` tested the swap lemma on 2,000 random covering families for each of (n, m) = (5, 3), (6, 3), (7, 3), (5, 4), (6, 4) and (7, 4). No failure was found, as the lemma predicts.

## Earlier claims

Yang-Guang Yang claimed and proved ρ(C) = S(n, d − 2) for every linear MDS code with 1 ≤ k < n earlier, in the GitHub repository [yangyangguang1991-tech/information-and-coding-01](https://github.com/yangyangguang1991-tech/information-and-coding-01), entry IC-01-C01, "Stopping redundancy of every linear MDS code" (repository created 18 December 2026). That is the same full statement, and it implies the Schwartz–Vardy conjecture. Its hand proof uses the same block-enlarging idea: undersized blocks are enlarged through their private targets. The proof here was found separately and adds a complete Lean proof. Before that, Han–Siegel–Roth (2009) had proved the cases d ≤ 5, and Han's thesis (2008) treats the conjecture as open beyond them.

## Status

- Proved and checked in Lean (no assumptions): ρ(C) = S(n, d − 2) for all linear MDS codes with 2 ≤ d ≤ n (Han–Siegel Conjecture 3).
- The value of S(n, t) itself is a separate combinatorial problem. For fixed k = n − t − 1 ≥ 2, the follow-up write-up [single-exclusion-number-fixed-k-asymptotics](../single-exclusion-number-fixed-k-asymptotics/writeup.md) shows S(n, n − k − 1) ∼ 2·C(n, k)/(2k + 1), answering Han–Siegel–Roth's fixed-k question; exact values are known only in special cases.
