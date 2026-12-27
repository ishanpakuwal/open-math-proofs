# Diagram matroids of permutations have the same Tutte polynomial as Pawlowski's positroids

**AI-assisted proof (Claude)**

**Source.** B. Pawlowski, *Catalan matroid decompositions of certain positroids*, arXiv:1502.00158 (2015; v2 2018), Section 5, Conjectures 5.3, 5.4 and 5.8. The author checked them through S_7.

**Result (proved).** For every permutation w in S_n:

1. (Conjecture 5.8, after swapping the two blocks of labels) X_w P_w = DM'_w, where DM'_w is the matroid of [A | I_n], i.e. DM_w with columns j and n+j exchanged for every j. Read literally with [I_n | A] (identity first, as in the paper) the statement fails already for w = 21: the only non-basis of [I_2 | A] is {2,3}, while X_w P_w misses {1,4}. This is a labelling slip in the paper (its Lemma 5.7, X_w M_w = M~_w, has the same slip), not an error in the conjecture; Conjectures 5.3 and 5.4 are unaffected, since DM'_w and DM_w are isomorphic.
2. (Conjecture 5.4) The Tutte polynomials of DM_w and P_w are equal.
3. (Conjecture 5.3) Hence DM_w has exactly sum over v >= w in Bruhat order, v avoiding 123, of C_{l_1+1}...C_{l_k+1} bases (Pawlowski's Theorem 1.1 gives this number for P_w).

Conjecture 5.5 (DM_w and P_w are isomorphic iff w avoids 21354) is **not** settled here.

## Setting

Rows are the points q in [n], drawn as (q, w(q)). For a point k put

- B_k = {q : w(q) <= w(k)} (on or below k), R_k = {q : q >= k} (on or right of k),
- SE_k = B_k ∩ R_k, U_k = B_k ∪ R_k (everything except NW_k = {q < k : w(q) > w(k)}).

A *pattern* gives each of the 2n columns a set of rows; its matroid is the transversal matroid on the columns: a column set X has rank equal to the largest matching between X and rows, a column only matching rows in its set. This is the matroid of a generic matrix with that zero pattern.

- P_w is the matroid of M_w, whose row q has support [w(q), q+n]. So column c <= n holds the rows with w(q) <= c, and column n+k holds R_k. Writing column w(k) as "the B-column of k": the pattern gives point k the pair (B_k, R_k).
- DM_w is the matroid of [I_n | A] with A zero on the Rothe diagram D(w). Since (q, w(k)) ∈ D(w) iff q ∈ NW_k, the pattern gives point k the pair ({k}, U_k): column k of I_n, and column n+w(k) of A, which is column w(k) of the n×n block.

Pawlowski's shift X_{n+k -> w(k)} acts on the column pair of point k. On patterns (his C_{n+k->w(k)}, Lemma 4.3 of arXiv:1410.7419), column w(k) becomes the union and column n+k the intersection: (B_k, R_k) becomes (U_k, SE_k). The n shifts act on disjoint column pairs.

For any set K of points let E_K be the pattern where the points in K carry (U_k, SE_k) and the others (B_k, R_k). So E_∅ gives P_w.

## Lemma 1 (one shift preserves rank counts)

Fix K and a point i ∉ K; let E = E_K and E' = E_{K∪{i}}. Write a = column n+i (set R_i in E, SE_i in E') and b = column w(i) (set B_i in E, U_i in E'). For s, t let C(E) be the collection of s-sets of columns of rank >= t in E. Then X_{a->b} C(E) = C(E').

Here X_{a->b} is Knutson's combinatorial shift of a collection: a member S with a ∈ S, b ∉ S becomes S - a + b, unless S - a + b is already in the collection.

*Proof.* Rank >= t means a matching of size t (deficiency form of Hall: for every row set Y, |N(Y) ∩ X| >= |Y| - (n - t)).

**(⊇)** This is Pawlowski's Lemma 5.6, redone for partial matchings. Take J ∈ C(E') with a matching π of size t.
- If a, b ∉ J, nothing changes.
- If a ∈ J and b ∉ J: SE_i ⊆ R_i and SE_i ⊆ B_i, so both J and J - a + b are in C(E). Then J stays fixed under the shift, and J ∈ X C(E).
- If b ∈ J and a ∉ J: if b is unmatched, or matched into B_i, then J ∈ C(E) and J stays fixed. Otherwise b is matched into R_i, so J - b + a ∈ C(E) and it shifts to J (or J ∈ C(E) already).
- If a, b ∈ J: if b is matched into B_i we are done. If b's row r is in R_i \ B_i, then either a is unmatched (give r to a) or a is matched to s ∈ SE_i ⊆ B_i (swap: a gets r, b gets s). Either way J ∈ C(E) and J stays fixed.

**(⊆)** Take I ∈ C(E) and look at its image J.
- If J = I - a + b: column b in E' contains R_i, so J ∈ C(E').
- If I has neither a nor b, or has b but not a: J = I is clearly in C(E').
- Otherwise J = I, and either (case 4) a, b ∈ I, or (case 5) a ∈ I, b ∉ I and I - a + b ∈ C(E).

Suppose I ∉ C(E'). Put d = n - t. There is a row set Y with |N'(Y) ∩ I| < |Y| - d, while |N(Y) ∩ I| >= |Y| - d. Only columns a and b differ. Column a is lost iff Y meets R_i but not SE_i. In case 4, column b is gained (to U_i) unless Y already meets B_i. So Y meets B_i and R_i but not SE_i, and |N(Y) ∩ I| = |Y| - d. In case 5, Hall for I - a + b in E forces b ∈ N(Y), so again Y meets B_i. Hence Y contains:
- a point z < i with w(z) < w(i),
- a point p > i with w(p) > w(i),
- no point of SE_i, and in particular not i.

Let z* be the largest such z in Y, and p* the such p in Y with the smallest w(p). Let Box = {k : z* < k < i, w(i) < w(k) < w(p*)}, and set Y' = Y ∪ {i} ∪ Box.

*Every column containing i meets Y, except SE_m columns with m ∈ Box.*
- B_m ∋ i gives w(m) > w(z*), so z* ∈ B_m.
- R_m ∋ i gives m <= i < p*, so p* ∈ R_m.
- U_m is covered by these two.
- SE_m ∋ i gives m < i and w(m) > w(i). It contains z* unless m > z*, and contains p* unless w(m) < w(p*). So it misses Y only if m ∈ Box.
- The pair of point i itself meets Y: B_i ∋ z* and R_i ∋ p*.

*Every column containing a point k ∈ Box contains i.*
- B_m ∋ k gives w(m) >= w(k) > w(i).
- R_m ∋ k gives m <= k < i.
- SE_m ∋ k gives m <= k < i and w(m) >= w(k) > w(i).

So the columns of I adjacent to Y' but not to Y are SE_m columns with m ∈ Box \ Y (if m ∈ Y, then SE_m ∋ m already meets Y), at most one per point. Then |N(Y') ∩ I| <= |Y| - d + |Box \ Y| < |Y| + 1 + |Box \ Y| - d = |Y'| - d. That contradicts I ∈ C(E). ∎

Since a shift does not change the size of a collection, |C(E)| = |C(E')| for all s, t. The numbers of column sets of each size and rank decide the Tutte polynomial, so **E and E' have equal Tutte polynomials**. With s = t = n, the bases satisfy X_{a->b} B(E) = B(E').

## Lemma 2 (E_[n] and DM'_w are the same matroid)

E_[n] puts U_k in column w(k) and SE_k in column n+k. DM'_w (the matroid of [A | I_n], the paper's [I_n | A] with the two blocks of labels swapped) puts U_k in column w(k) and {k} in column n+k; in this labelling the pair of point k is ({k}, U_k) as before. The U-columns agree, and {k} ⊆ SE_k, so every set independent in DM'\_w is independent in E\_[n].

For the converse, let A_q be the set of columns of E_[n] containing row q. If q ∈ SE_k \ {k}, then A_k ⊆ A_q:
- If k ∉ NW_m but q ∈ NW_m, then k < q < m and w(k) > w(q) > w(m), so k ∈ NW_m, a contradiction.
- If k ∈ SE_m, then q > k >= m and w(q) < w(k) <= w(m), so q ∈ SE_m.

Take an independent set and a matching of it that sends the most SE-columns n+k to their own row k. Suppose n+k is matched to q ≠ k. If row k is unmatched, move n+k to k. Otherwise k is matched to some column y ∈ A_k ⊆ A_q, and we swap: q takes y, k takes n+k. Column y was not matched to its own row, because only n+k counts as "own" for row k. Either way the count goes up, a contradiction. So the set is independent in DM'_w. ∎

## Proof of the result

Apply Lemma 1 for i = 1, ..., n in turn (K = {1, ..., i-1}). This gives:
- B(E_[n]) = X_{n+n->w(n)} ... X_{n+1->w(1)} P_w = X_w P_w;
- Tutte(E_[n]) = Tutte(P_w).

Lemma 2 gives E_[n] = DM'_w, which is DM_w up to the relabelling j <-> n+j. This proves Conjecture 5.8 (with the block swap) and Conjecture 5.4. Conjecture 5.3 follows from 5.4 (number of bases = T(1,1)) together with Pawlowski's published Theorem 1.1 (#P_w = the Catalan sum), which is used here and not reproved. ∎

The proof works for any order of the shifts, and for any intermediate set K.

## Computer checks (separate from the proof)

- `checks/c.c`: #bases(DM_w) equals the Theorem 1.1 sum for all w in S_n, n <= 8 (40,320 permutations at n = 8; the author had n <= 7).
- `checks/s.py`, `checks/s2.py`: the number of bases of E_K is the same for all 2^n sets K, for all w, n <= 5 (and along the order 1..n for n <= 6).
- `checks/t.py`: full Tutte polynomials (rank-size counts) of all E_K and DM_w agree, for all w, n <= 5.

## Lean check

`lean/DiagramMatroid.lean` (about 1,000 lines; Lean 4.36.0, Mathlib v4.36.0). It has no `sorry`, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`. It starts from the paper's own definitions:
- `Mpat` is M_w, with row q supported on [w(q), q+n];
- `Rothe` is D(w) = {(i, w(j)) : i < j, w(i) > w(j)};
- `DMpat` is the paper's [I_n | A], and `DMpat'` is the same matrix with its two blocks of labels swapped.

A column set is independent when it can be matched injectively into rows through allowed positions. That is the matroid of a generic matrix with the given zero pattern. Rank is the largest such matching.

Proved:
- `DM.conj58`: Xw w (bases of M_w) = bases of [A | I_n]. Here `Xw` is Knutson's collection shift X_{n+i -> w(i)}, applied for i = 1, then 2, …, then n.
- `DM.conj54_counts`: for all s and r, P_w and the paper's DM_w = [I_n | A] have the same number of s-sets of rank r.
- `DM.conj54`: equal Tutte polynomials, with T = Σ_X (x-1)^(r(E)-r(X)) (y-1)^(|X|-r(X)) in ℤ[x,y].

Inside the file: Hall's theorem in deficiency form (from Mathlib's Hall), the shift lemmas, Lemma 1 (`one_shift`, with the Box argument in `dir_sub`), and Lemma 2 (`Coll_univ`).

Nothing is assumed. Conjecture 5.3 is the one exception: it also needs Pawlowski's Theorem 1.1, which is not formalised, so 5.3 lies outside the complete-Lean claim.

## Earlier claims

Searched 2026-12-27:
- GitHub READMEs, code and issues (arXiv id, author, "diagram matroid");
- the large collections of AI-written results;
- Z. He's catalogue;
- DataCite / Zenodo (three queries);
- the web, including the FPSAC 2015 paper by Pawlowski, which does not treat these matroids.

Pawlowski's arXiv:1410.7419 shows that the diagram variety is a component of the shifted rank variety (geometry, no matroid count). Nothing found that proves Conjectures 5.3, 5.4 or 5.8. No published version of 1502.00158 was found (arXiv v2, 2018, is the latest); the citing paper found (arXiv:1512.04513, Dehn–Sommerville and the Catalan matroid) cites only Theorem 1.1 and does not treat these conjectures.
