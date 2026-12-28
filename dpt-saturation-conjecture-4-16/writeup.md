# Proof of Conjecture 4.16 of Dudek, Pikhurko and Thomason: sat(n, T₃²) = sat(n, [T₃², T₃³]) = 3n − 2

**AI-assisted proof (Claude)**

Status: full solve for every n ≥ 2, with a complete Lean proof of both halves from the paper's definitions (folder lean/).

## The question

A. Dudek, O. Pikhurko and A. Thomason, *On minimum saturated matrices*, arXiv 0909.1970 (Graphs and Combinatorics 29 (2013)). All matrices have entries 0 and 1. A simple matrix has no repeated columns. For a family F of matrices, a simple matrix M with n rows is F-saturated if it contains no member of F as a submatrix, up to permuting rows and columns, but adding any column that is not already in M creates one. sat(n, F) is the least number of columns of an F-saturated matrix with n rows.

T₃² is the 3 × 3 matrix whose columns are 110, 101, 011. [T₃², T₃³] is the 3 × 4 matrix with the extra column 111.

**Conjecture 4.16** (Conjecture 3 in the authors' copy of the journal version). sat(n, T₃²) = sat(n, [T₃², T₃³]) = 3n − 2 for every n ≥ 7.

The authors give the upper bound, report a computer check for n = 3 to 6, and note the lower bound sat(n, T₃²) ≥ n + c√n for a constant c (Remark 4.17). Our SAT runs confirmed the T₃² case for n = 7 and n = 8.

**Theorem.** For every n ≥ 2, sat(n, T₃²) = sat(n, [T₃², T₃³]) = 3n − 2. (For n = 2 both values are 4, because a saturated matrix must hold all four columns. For n = 1 the value is 2, not 1, so n ≥ 2 is the right range.)

## Set language

Read a column as the set of rows where it has a 1, so M is a family of subsets of [n]. A submatrix copy of T₃² on rows {a, b, c} means that M has members whose traces on {a, b, c} are {a, b}, {a, c} and {b, c}. For [T₃², T₃³] we also need a member that contains {a, b, c}.

For Y ⊆ [n], let cl(Y) be the intersection of all members that contain Y, or [n] if no member contains Y.

## Step 1: what saturation gives

Let M be saturated for F = T₃² or F = [T₃², T₃³]. Let Y ∉ M. Adding Y creates a copy of F on some rows T = {a, b, c}. The new column must be used in the copy, and its pattern on T must be absent from M, because otherwise M already contained F.

(a) **Small sets.** If |Y| ≤ 1, the trace of Y on any triple has at most one element, so it is not a column of F. Hence ∅ and every singleton is in M.

(b) **Sets inside a member.** Suppose Y ⊆ S for some S ∈ M. Then Y cannot supply 111 on T, because T ⊆ Y ⊆ S and S already does. So Y's trace on T is a 2-set, say {a, b}, with c ∉ Y. M has members with traces {a, c} and {b, c} on T, plus a member containing T when F = [T₃², T₃³]. No member has trace {a, b}: such a member would complete F with these columns. So:
- c ∈ cl(ab), since every member containing a and b contains c;
- b ∉ cl(ac) and a ∉ cl(bc).

(c) **M is closed under intersection.** Let A, B ∈ M and suppose Y = A ∩ B ∉ M. Y lies inside A, so (b) gives a, b ∈ Y and c ∉ Y with c ∈ cl(ab). But A and B both contain a and b, so c ∈ A ∩ B = Y. This is a contradiction. So cl(ab) ∈ M whenever some member contains a and b.

(d) **Every pair lies in a member.** For F = T₃², [n] ∈ M, because [n] has no triple on which it shows a 2-set pattern. For F = [T₃², T₃³], suppose no member contains u and v, and add Y = {u, v}. Y can only supply its 2-set pattern {u, v} on some T ∋ u, v. Completing F then needs a member containing T ⊇ {u, v}, which does not exist. So Y would not create F. Since Y ∉ M, this contradicts saturation. Families for [T₃², T₃³] that leave out [n] do exist, for example all sets of size at most 2, so this step is needed.

## Step 2: a rank lemma

Put p_i = (i, i²) ∈ ℚ², so no three points lie on a line. For a pair ij, let r(ij) ∈ (ℚ²)ⁿ be the vector with p_i − p_j in place i, p_j − p_i in place j, and 0 elsewhere (the rigidity row of the edge ij). For a set E of pairs, let rk(E) be the dimension of the span of its rows.

- **Upper bound.** For a set S with s ≥ 2 elements, rk(K_S) ≤ 2s − 3. Every row of K_S is supported on S and is orthogonal to three vectors supported on S: the two translations (1, 0) and (0, 1) at every point of S, and the rotation (−y_i, x_i) at p_i = (x_i, y_i). These three are independent, because S has two points with different x-coordinates.
- **Growth.** Let W be spanned by rows that vanish in place c, and let a ≠ b with a, b ≠ c. Then dim(W + ⟨r(ac), r(bc)⟩) = dim W + 2. In place c the two new rows are p_c − p_a = (c − a)(1, c + a) and p_c − p_b = (c − b)(1, c + b), which are independent.
- **Lower bound.** rk(K_n) ≥ 2n − 3 for n ≥ 2: start from the edge 12 (rank 1) and add each vertex k ≥ 3 with the edges 1k and 2k.

**Key lemma.** Let S ∈ M with s = |S| ≥ 2, and let G_S be the set of pairs ab ⊆ S with cl(ab) ≠ S. Then rk(G_S) ≥ 2s − 4.

*Proof.* If G_S contains every pair of S, then rk(G_S) = rk(K_S) ≥ 2s − 3 by the lower bound applied inside S. Otherwise choose a, b ∈ S with cl(ab) = S, and let Y = {a, b} with no edges chosen yet. While Y ≠ S: cl(Y) ⊇ cl(ab) = S ⊋ Y, so Y ∉ M, and Y ⊆ S. By Step 1(b) there are a', b' ∈ Y and c ∉ Y with c ∈ cl(a'b') ⊆ S, b' ∉ cl(a'c) and a' ∉ cl(b'c). Since b' ∈ S, cl(a'c) ≠ S, so a'c ∈ G_S; likewise b'c ∈ G_S. Add c to Y together with these two edges. The edges chosen so far vanish in place c, so the rank rises by 2. After s − 2 steps Y = S and the chosen edges, all in G_S, have rank 2(s − 2). ∎

## Step 3: the count

List the members of M with at least two elements as S_1, …, S_m, in order of nondecreasing size. Let E_k be the union of K_{S_1}, …, K_{S_k}. Take a pair ab ∈ G_{S_k}. By Step 1(c), cl(ab) is a member; it is properly contained in S_k, so it is smaller and appears earlier, and it contains ab. So G_{S_k} ⊆ E_{k−1}. By submodularity of rank,

rk(E_k) − rk(E_{k−1}) ≤ rk(K_{S_k}) − rk(E_{k−1} ∩ K_{S_k}) ≤ (2s_k − 3) − (2s_k − 4) = 1.

By Step 1(c) and (d), every pair lies in some S_k, so E_m = K_n and rk(E_m) ≥ 2n − 3. Hence m ≥ 2n − 3. Adding ∅ and the n singletons from Step 1(a) gives |M| ≥ 3n − 2.

## Step 4: the construction

Let M consist of ∅, the n singletons, [n], and the pairs {1, i} and {i, n} for 2 ≤ i ≤ n − 1. Then |M| = 1 + n + 1 + 2(n − 2) = 3n − 2. This is the authors' example.

- **No copy of T₃² or [T₃², T₃³].** On a triple T, a 2-set trace can only come from a 2-element member inside T, because [n] shows 111 and singletons show at most one element. So a copy needs a triangle among the pairs {1, i}, {i, n}. These pairs form the complete bipartite graph between {1, n} and {2, …, n − 1}, which has no triangle.
- **Saturation.** Let Y ∉ M. Then 2 ≤ |Y| ≤ n − 1 and Y is not one of the listed pairs.
  - If 1, n ∈ Y, pick m ∉ Y (necessarily 2 ≤ m ≤ n − 1). On T = {1, m, n}, Y shows {1, n}, and M has {1, m}, {m, n} and [n].
  - Otherwise Y contains two middle elements i, j (a set with at most one middle element and not both ends is a listed pair or has size ≤ 1). Let e ∈ {1, n} with e ∉ Y. On T = {i, j, e}, Y shows {i, j}, and M has {i, e}, {j, e} and [n].
  
  In both cases Y completes both T₃² and [T₃², T₃³].

So both sat values are at most 3n − 2, and by Step 3 they equal 3n − 2. ∎

## Checks

- `check.py` checks the construction for n = 2 to 9 and confirms the value 3n − 2 for both matrices for n = 3 to 5 with a SAT solver (`check_output.txt`).
- Earlier computer checks: all T₃²-saturated families up to isomorphism for n ≤ 6, plus SAT for n = 7 and 8, all have at least 3n − 2 columns. For [T₃², T₃³], an encoding that does not force [n] ∈ M finds no saturated family below 3n − 2 for n = 4, 5, 6, 7. The smallest families without [n] have 15 columns at n = 5 and 19 at n = 6.
- Step 1 (the closure structure) was checked by computer against every saturated family for n ≤ 6.
- The rank count of Steps 2 and 3 was tested on random saturated families up to n = 7.

## Lean proof

The folder lean/ is a Lake project (Lean 4.36.0, Mathlib v4.36.0, 1,093 lines). Build it with `lake exe cache get` and then `lake build`. A clean build takes about half a minute after the Mathlib cache.

- `D416.conjecture_4_16_T32 (n) (hn : 2 ≤ n) : IsLeast {k | ∃ M, Saturated T32 M ∧ M.card = k} (3 * n - 2)`
- `D416.conjecture_4_16_T32T33 (n) (hn : 2 ≤ n) : IsLeast {k | ∃ M, Saturated T32T33 M ∧ M.card = k} (3 * n - 2)`

`Contains` and `Saturated` follow the paper: a matrix is a finite set of distinct columns `Fin n → Bool`, and a copy of `F` is an injective choice of 3 rows and of columns that reproduces `F`, with rows and columns in any order. Both theorems depend only on the axioms propext, Classical.choice and Quot.sound (`lake env lean Check.lean` prints them; see axioms_output.txt). There is no `sorry` and no native_decide.

The files:
- Rank.lean: rigidity rows, the growth step and the growth induction.
- Upper.lean: the bound rk(K_S) ≤ 2s − 3.
- Count.lean: Step 1(c), the key lemma, the count and |M| ≥ 3n − 2 for any family with the Step 1 properties.
- Main.lean: the paper's definitions, Step 1 for both matrices, the construction, and the two theorems.

## Earlier claims

We found no earlier proof. Searched on 28 December 2026:
- GitHub issues, READMEs and code: arXiv id, author names, "saturated matrices", "rigidity", "3n−2".
- Z. He's catalogue, the AccelerateHumanity candidates list and the MathNotSlop README.
- DataCite and Zenodo, deleted records included.
- The six papers that OpenAlex lists as citing the source. The text of five was searched (Saturating Sperner families, Fulek–Keszegh, Geneson, ordered-graph saturation, continuous Turán numbers). They cite the paper as background and say nothing on this conjecture. The sixth, the 2021 edition of the survey of saturated graphs ([DS19](https://doi.org/10.37236/41)), was read only in part. The part read names the paper once, for the definition of saturated matrices.
- Recent papers on forbidden configurations by Anstee and coauthors, and *VC-saturated set systems* by Frankl, Kiselev, Kupavskii and Patkós ([arXiv:2005.12545](https://arxiv.org/abs/2005.12545)), which studies a different quantity.
- The authors' copy of the journal version still states this as a conjecture (Conjecture 3 there).
