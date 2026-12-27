# The stopping redundancy of an MDS code depends only on its length and dimension

**AI-assisted proof (Claude)**

## The question

Schwartz and Vardy, "On the stopping distance and the stopping redundancy of codes", IEEE Trans. Inform. Theory 52(3) (2006), 922–932 (arXiv cs/0503058), defined the *stopping redundancy* ρ(C) of a linear code C. It is the least number of rows of a parity-check matrix H of C (any matrix with kernel C) whose smallest stopping set has size d(C). They conjectured that for MDS codes ρ(C) depends only on the length n and the minimum distance d, equivalently on n and k = n − d + 1, and not on the particular code or field.

Han, Siegel and Roth, "Single-exclusion number and the stopping redundancy of MDS codes", IEEE Trans. Inform. Theory 55(9) (2009), 4155–4166 (arXiv 0712.2857), proved the conjecture for d ≤ 5, where ρ(C) = S(n, d−2) is the single-exclusion number. They also proved it in an asymptotic sense when d = o(√n) or k = o(√n), and wrote that their approach cannot settle the general case. Han's UCSD thesis (2008) gives the same status.

## Result

**Theorem.** Let C be a linear [n, k] MDS code over any finite field F_q. Then ρ(C) = σ(n, k). Here σ(n, k) is the least size of a family of subsets of {1, …, n}, each empty or of size at least k + 1, that meets every set T with 1 ≤ |T| ≤ n − k in exactly one element.

**Corollary (the Schwartz–Vardy conjecture).** Any two linear MDS codes with the same n and k, over the same field or over different fields, have the same stopping redundancy.

The whole proof is checked in Lean 4 with Mathlib, with nothing assumed (see below).

σ(n, k) is a purely combinatorial number. The companion write-up [han-siegel-stopping-redundancy-conjecture](../han-siegel-stopping-redundancy-conjecture/writeup.md) goes further: a short swap lemma shows σ(n, k) = S(n, d − 2), the single-exclusion number, so ρ(C) = S(n, d − 2) for 1 ≤ k ≤ n − 1. That is the Han–Siegel conjecture (ISIT 2006, Conjecture 3), and it is also checked in Lean.

## Proof

Write m = n − k. An MDS code has every nonzero codeword of weight at least m + 1 = d. A *stopping set* of H is a nonempty set S of columns such that no row of H has exactly one nonzero entry in S.

**Columns.** Choose a linear map π: F^n → F^m that is onto and has kernel C (C's quotient map), and let g_1, …, g_n be the images of the unit vectors, so that π(x) = Σ x_j g_j. Any m of the g_j are linearly independent: a dependency on at most m columns would be a nonzero codeword of weight at most m. So any m columns span F^m.

**Step 1 (only supports matter).** Whether S is a stopping set depends only on the supports of the rows of H. Every row of a parity-check matrix lies in the dual code C⊥. A nonzero v ∈ C⊥ has weight at least k + 1. Otherwise its support W has size at most k, and since the m columns outside W span F^m, there is a codeword equal to e_j on W for any j ∈ W; then v·c = v_j, which is nonzero for j in the support.

**Step 2 (full rank is automatic).** Suppose the rows of H lie in C⊥ and H has no stopping set of size below d. Then ker H ⊇ C. Every nonzero x ∈ ker H has a stopping set as its support, because a row h with exactly one nonzero entry h_j in supp(x) gives h·x = h_j x_j ≠ 0. So such x have weight at least d. Given x ∈ ker H, fix k coordinates K and use the columns outside K to find c ∈ C that agrees with x on K. Then x − c ∈ ker H vanishes on K, so it has weight at most m < d, hence x = c ∈ C. So ker H = C.

Asking for stopping sets of size at least d, rather than exactly d, changes nothing: the support of a minimum-weight codeword is itself a stopping set, so the smallest stopping set never exceeds d.

Hence ρ(C) is the least size of a family of supports of dual codewords that singly hits every T with 1 ≤ |T| ≤ m. Since these supports are empty or of size at least k + 1, ρ(C) ≥ σ(n, k). For the reverse inequality it is enough to turn an optimal family for σ(n, k) into a family of dual supports that is no larger.

**Step 3 (sets of size k + 1).** Every set Y of size k + 1 is the support of a dual codeword. The m − 1 columns outside Y span a hyperplane. A nonzero functional f vanishing on it is nonzero on every column in Y, because adding any such column gives m independent columns. Then v_j = f(g_j) is in C⊥, since v·c = f(π(c)) = 0, and supp(v) = Y.

**Step 4 (a Bush-type bound).** If m ≥ 2 then k ≤ q − 1. Fix m − 2 columns B. For each of the other k + 2 columns R, the vectors in span(B, R) but not in span(B) form a set of size q^{m−1} − q^{m−2}. These sets are pairwise disjoint, because a common vector would put B, R, R′ in a dependent position. They are also disjoint from span(B). Counting gives q^{m−2} + (k + 2)(q^{m−1} − q^{m−2}) ≤ q^m, that is, k + 2 ≤ q + 1.

**Step 5 (all larger supports when k ≤ q − 2).** By induction on |W| ≥ k + 1, every W is a dual support. Take j ∈ W. Take x with support W ∖ {j} (induction), and y with support {j} ∪ Z, where Z is any k elements of W ∖ {j} (Step 3). Then x + λy has support exactly W unless λ = 0 or λ = −x_l / y_l for some l ∈ Z. That excludes at most k + 1 < q values. So when k ≤ q − 2, every family allowed in σ(n, k) consists of dual supports, and ρ(C) = σ(n, k).

**Step 6 (the case k = q − 1).** By Step 4, only k = q − 1 with m ≥ 2 remains. (If m ≤ 1, all allowed nonempty sets have size k + 1, and Step 3 applies.)

- *q = 2 (k = 1, binary repetition code).* The n − 1 path edges {i, i + 1} have size 2 = k + 1, so Step 3 realises them. They singly hit every nonempty proper subset, so ρ(C) ≤ n − 1. Also σ(n, 1) ≥ n − 1. To see this, apply Steps 1–5 to the ternary repetition code, which has k = 1 ≤ 3 − 2. A hitting family realised there gives a parity-check matrix with kernel of dimension 1, so it has at least n − 1 rows.
- *m ≥ 4, q ≥ 3: impossible.* Puncturing C to its first q + 2 coordinates gives a [q + 2, q − 1] MDS code, whose q + 2 columns lie in F^3 with any 3 independent. Take Q on no line through a column (there are at most (q + 2)q < q^3 vectors to avoid). By the counting of Step 4 with |B| = 1, for each column P there is exactly one other column R with Q ∈ span(P, R). This pairing has no fixed points, so q + 2 is even, and q is even, hence q ≥ 4. Puncturing to q + 3 coordinates gives q + 3 columns in F^4 with any 4 independent. Take Q in the span of no pair of columns (at most (q + 3)q + C(q + 3, 2)(q − 1)² < q^4 vectors to avoid, for q ≥ 4). For each ordered pair (P, P′) there is exactly one third column R with Q ∈ span(P, P′, R), and (P, P′) ↦ (P′, R) has order 3 and no fixed points, so 3 divides (q + 3)(q + 2). Using instead Q = g_A + g_B and only the other q + 1 columns gives 3 | (q + 1)q. Together these force 3 | q. A prime power cannot be divisible by both 2 and 3. (In this case the elementary count replaces the results of Bruen–Silverman, Math. Z. 183 (1983), and Casse (1979) on arcs in PG(3, q).)
- *m = 2.* The allowed sets have size n − 1 or n. A full set hits only singletons {t}. Each such t also lies in a set of size n − 1, namely the hitter of a pair avoiding t. So full sets can be dropped, leaving only sets of size k + 1.
- *m = 3 (n = q + 2 ≥ 5).* Hitting a triple needs a set of size n − 2 whose complement lies in the triple, so every point lies in some set of size n − 2. Replace a set of size n − 1, say the complement of x, by the complement of {x, c}, where c is chosen so that some set of size n − 2 contains x but not c. Every set T that loses its hitter is {x, c} or {c}, and both are hit elsewhere. Repeat this, then drop full sets as for m = 2. All remaining sets have size k + 1.

In every case an optimal family becomes a family of dual supports of the same size or smaller, so ρ(C) = σ(n, k). ∎

## Lean proof

`lean/SchwartzVardy.lean` (1,414 lines; Lean 4.36.0, Mathlib v4.36.0). The final statement is:

```lean
theorem schwartz_vardy {F F' : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field F'] [Fintype F'] [DecidableEq F'] {n : ℕ}
    (C : Submodule F (Fin n → F)) (C' : Submodule F' (Fin n → F'))
    (hC : SV.IsMDS C) (hC' : SV.IsMDS C') (hk : Module.finrank F C = Module.finrank F' C') :
    SV.stopRed C = SV.stopRed C'
```

Definitions in the file:
- `IsMDS C`: every nonzero codeword has weight ≥ n − k + 1.
- `IsStopping H S`: S is nonempty and no row has exactly one nonzero entry in S.
- `IsGoodPCM C H`: ker H = C and every stopping set has size ≥ n − k + 1.
- `stopRed C`: the least number of rows of such an H.

It also proves `stopRed_eq_sigma : stopRed C = sigma n k`. `#print axioms schwartz_vardy` reports only `propext`, `Classical.choice` and `Quot.sound`. To compile, run `lake exe cache get`, then `lake env lean SchwartzVardy.lean`.

## Computer checks (not part of the proof)

`check.py` (output in `check_output.txt`) runs on the Reed–Solomon codes [6, 2], [7, 2] and [7, 1] over F_7 and over F_11. It lists every dual codeword and confirms that the number with support exactly W depends only on |W|, k and q. It also computes σ(n, k) with a MaxSAT solver: σ(6, 2) = 6, σ(7, 2) = 9 and σ(7, 1) = 6. In each case families of (k + 1)-sets alone already reach the minimum, in line with the Han–Siegel conjecture, which the companion write-up proves.

## Earlier claims

Yang-Guang Yang claimed and proved ρ(C) = S(n, d − 2) for every linear MDS code with 1 ≤ k < n earlier, in the GitHub repository [yangyangguang1991-tech/information-and-coding-01](https://github.com/yangyangguang1991-tech/information-and-coding-01), entry IC-01-C01, "Stopping redundancy of every linear MDS code" (repository created 18 December 2026). That is the same full statement, and it implies the Schwartz–Vardy conjecture. Its hand proof uses the same block-enlarging idea: undersized blocks are enlarged through their private targets. The proof here was found separately and adds a complete Lean proof.

We also read these papers that cite Han–Siegel–Roth or work on stopping redundancy:
- Tsunoda–Fujiwara–Ando–Vandendriessche, arXiv 1609.03547 (separating redundancy);
- Yakimenka–Skachek, arXiv 1804.06770 (binary codes);
- Qi–Tang–Liu–Ma, IEICE Trans. Fundamentals E108-A(5) (2025) (binary cycle codes);
- Eid, Mathematics 12 (2024) 3522 (stopping sets of AG codes);
- Han's 2008 thesis.

None of them settles the conjecture. Not every paper citing Han–Siegel–Roth was read. Earlier work used here: the weight results of Ezerman–Grassl–Solé (arXiv 0908.1669) and Alderson (arXiv 1910.05634), which motivated Step 5 (the proof avoids them), and the nonexistence results of Bruen–Silverman (1983) and Casse (1979), which Step 6 reproves for this case.

## Status

- Proved and checked in Lean (no assumptions): the Schwartz–Vardy conjecture for all linear MDS codes, with ρ(C) = σ(n, k).
- Follow-up (companion write-up [han-siegel-stopping-redundancy-conjecture](../han-siegel-stopping-redundancy-conjecture/writeup.md), also checked in Lean): σ(n, k) = S(n, n − k − 1), so ρ(C) = S(n, d − 2), the Han–Siegel conjecture.
- The growth of this number for fixed k is treated in [single-exclusion-number-fixed-k-asymptotics](../single-exclusion-number-fixed-k-asymptotics/writeup.md), where the upper bound is proved by hand only.
