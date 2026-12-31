# Matching and lattice-path determinants of lozenge regions: Cook–Nagel's Question 12.1

**AI-assisted proof (Claude)**

## The question

D. Cook II and U. Nagel, *Enumerations of lozenge tilings, lattice paths, and perfect
matchings and the weak Lefschetz property*, [arXiv:1305.1314](https://arxiv.org/abs/1305.1314),
Section 12:

> According to Theorem 5.17, the determinants of N(T) and Z(T) have the same absolute value if
> T is a balanced triangular subregion [...]. However, we are not aware of any example, where the
> mentioned equality is not true. This raises the following question:
>
> **Question 12.1.** Let T ⊂ T\_d be any non-empty balanced subregion. Is then the equality
> |det Z(T)| = |det N(T)| always true?

Here a subregion is any set of unit triangles of the triangular region T\_d (the paper's
Section 2). Z(T) is the bi-adjacency matrix of the graph whose vertices are the triangles of T
(an upward and a downward triangle are joined when they share an edge), so its permanent counts
the lozenge tilings of T. N(T) is the lattice path matrix of Section 5.2:
N(T)(i,j) is the number of lattice paths **in ℤ²** from A\_i to E\_j, a binomial coefficient.

## Results

**Theorem 1 (the question as stated has answer no).** Take d = 4 and let T keep the upward
triangles (0,3,0), (1,0,2), (1,1,1), (1,2,0), (2,0,1) and the downward triangles (0,0,2),
(0,2,0), (1,0,1), (1,1,0), (2,0,0) (labels are the exponents of x^a y^b z^c). Then T is a
connected balanced region with exactly one lozenge tiling, |det Z(T)| = 1, and
|det N(T)| = 2.

The same region shows that the paper's **Theorem 5.9** (Σ\_τ lpsgn τ = det N(T) for every
non-empty balanced subregion) fails outside triangular regions: the left side is ±1, the right
side is −2.

**Theorem 2 (the intended statement is true).** Let N\_L(T) be the matrix whose (i,j) entry
counts lattice paths from A\_i to E\_j that stay **inside L(T)**, in the paper's sense
(Section 5.2: sequences of vertices of L(T) with East or Southeast steps; this is the count used
in the paper's Theorem 5.7). Then for every non-empty balanced subregion T ⊂ T\_d,

  |det Z(T)| = |det N\_L(T)|.

The same holds if only steps across lozenges of T are allowed, and both versions hold for any
finite sets of upward and downward triangles. A stronger statement, that msgn τ · lpsgn τ is
the same for all lozenge tilings τ of T, is proved by hand in the Remark below. For triangular subregions the two matrices N\_L(T) and N(T) can differ entry by entry
(when paths in ℤ² cross a puncture), but their determinants had the same absolute value in
every triangular region we tried, in agreement with the paper's Theorem 5.17.

So the answer to Question 12.1 is "no" with the paper's N(T), and "yes" with paths counted in
L(T), which is what the remark after the question ("extend the bijection between signed perfect
matchings [...] and signed families of non-intersecting lattice paths [...] to arbitrary balanced
subregions") asks for.

## Proof of Theorem 1

Coordinates as in the paper: the vertex of L(T) on the upper-left edge of the upward triangle
x^a y^b z^c sits at (d−1−b, a); that edge is shared with the downward triangle x^a y^b z^{c−1}
(when c ≥ 1). The A-vertices are those lying only on a triangle of T that points up, the
E-vertices those lying only on one that points down.

* A-vertices: (0,3,0) at (0,0) and (1,2,0) at (1,1).
* E-vertices: (0,0,3) at (3,0) and (0,2,1) at (1,0).
* Lattice paths in ℤ² (steps right and down): N(T) = [[1, 1], [3, 1]], det N(T) = −2.
* Z(T) (rows: downward triangles in the order above; columns: upward triangles in the order
  above) is
  [[0,1,0,0,0],[1,0,0,1,0],[0,1,1,0,1],[0,0,1,1,0],[0,0,0,0,1]], with det Z(T) = −1 and
  permanent 1. The tiling is forced: (0,0,2) has the single neighbour (1,0,2), (2,0,0) the
  single neighbour (2,0,1), and then the rest follows.

The three paths from A\_2 = (1,1) to E\_1 = (3,0) in ℤ² leave L(T): inside L(T) only one
non-intersecting family exists, and N\_L(T) = [[0,1],[1,1]] has determinant −1, as Theorem 2
says. A random search over T\_4 and T\_5 ([scripts/srch.py](scripts/srch.py)) found six connected regions with
tilings and |det Z| ≠ |det N|; the one above is the smallest of them.

## Proof of Theorem 2

The proof below needs no tilings and no non-intersecting paths. It works for any finite sets
U of upward and D of downward triangles; they need not lie in one triangle T\_d.

Name each vertex of L(T) by the label u = (a,b,c) of the upward triangle whose upper-left edge
carries it; that edge is shared with the downward triangle u − e\_z. So the vertex u lies on a
triangle of T iff u ∈ U or u ∈ e\_z + D, and these vertices form L(T). A = U ∖ (e\_z + D) and
E = (e\_z + D) ∖ U.

A **step** of a lattice path in L(T) goes from a vertex u to a vertex w = u − e\_x + e\_z or
u − e\_y + e\_z of L(T); in the paper's coordinates (d−1−b, a) these are the steps down and to the
right. Every step raises c by one. The proof uses only two facts about steps: they raise c by
one, and for u ∈ U and v ∈ D there is a step from u to v + e\_z iff u = v + e\_x or u = v + e\_y.
Both the paper's steps and the *lozenge steps* (from u ∈ U across the lozenge {u, v}, v ∈ D,
u = v + e\_x or v + e\_y, to v + e\_z) satisfy these; the two kinds can differ only at steps out
of E or into A, which step 2 below deletes.

1. Let S be the 0/1 matrix on L(T) with S(u,w) = 1 iff there is a step from u to w, and
   M = I − S. By induction on k, S^k(u,w) is the number of k-step paths from u to w. Since
   steps raise c, S^B = 0 for B = 1 + max c, so P = Σ\_{k<B} S^k counts all paths in L(T) and
   M P = I − S^B = I. So N\_L(T) is the (A rows, E columns) submatrix of P = M⁻¹, and
   det M = ±1.
2. Delete from M the rows in E and the columns in A. The rows left are the vertices u ∈ U
   and the columns left are the vertices w = v + e\_z with v ∈ D. The entry at (u, v + e\_z) is
   1 if u = v + e\_z (the two triangles form a lozenge across that edge), −1 if u = v + e\_x or
   v + e\_y (a step, by the second fact), and 0 otherwise. Multiplying row u by (−1)^{c(u)} and column v + e\_z by
   (−1)^{c(v)+1} removes the signs, since a step keeps c(u) = c(v). So this submatrix is
   Z(T)ᵀ up to signs of rows and columns.
3. Jacobi's complementary minor identity (for an integer matrix M with integer inverse P,
   |det P\_{A,E}| = |det M\_{V∖E, V∖A}|) gives |det N\_L(T)| = |det Z(T)|. ∎

For the identity in step 3: let Y have the columns e\_w for w ∉ A and P e\_w for w ∈ E. With
rows ordered A, V∖A it is block triangular with det Y = ± det P\_{A,E}; M Y has columns M e\_w
(w ∉ A) and e\_w (w ∈ E), and with rows ordered V∖E, E it is block triangular with
det(MY) = ± det M\_{V∖E, V∖A}. Take determinants of M Y.

**Remark (by hand, not in Lean).** Together with the standard bijection between tilings and
non-intersecting path families in L(T) (lozenge steps) and the Lindström–Gessel–Viennot lemma,
the following stronger statement implies Theorem 2: msgn τ · lpsgn τ is the same for all tilings
τ of T (equal absolute values for one region do not by themselves give this). A proof: with
Ψ: D → U (v ↦ v + e\_z off E, and the downward triangle of E\_j ↦ the upward triangle of A\_j)
and Π: U → D the matching of τ, the permutation Ψ∘Π fixes the upward triangles of z-lozenges
and its other cycles follow the cycles of λ through the path steps, so
sgn(Ψ∘Π) = (−1)^{K−m} sgn λ with K the number of x/y-lozenges. K is the same for every tiling,
because the number z\_c of z-lozenges whose upward triangle has z-exponent c satisfies
z\_c − z\_{c+1} = up\_c − down\_c (numbers of upward and downward triangles of T with z-exponent c).

## What is checked how

* **Theorem 1: in Lean** ([lean/Lozenge.lean](lean/Lozenge.lean), Lean 4.36.0 + Mathlib v4.36.0, axioms
  propext, Classical.choice, Quot.sound only; `decide` and `decide +kernel`, no
  native\_decide). The file builds Z(T) from the adjacency rule and N(T) from the paper's
  definitions (the A/E rule, the coordinates (d−1−b, a), binomial path counts in ℤ²) and proves
  `det_Z : Z.det = -1`, `perm_Z : Z.permanent = 1`, `one_tiling` (exactly one perfect matching),
  `det_N : N.det = -2`, `question_12_1_false : |Z.det| ≠ |N.det|`, and
  `theorem_5_9_fails` (no choice of signs ±1 on the tilings makes their sum equal det N(T)).
* **Theorem 2: in Lean** ([lean/LozengeGeneral.lean](lean/LozengeGeneral.lean), 343 lines, same three axioms).
  Headline `LozengeDet.question_12_1`: for any finite sets `U`, `D` of labels in ℕ³ and any
  orderings `b`, `c` of `D`, `U` and `a`, `e` of `A`, `E`,
  `|det (Zent (b i) (c j))| = |det (pathsL U D (stepV U D) (a i) (e j))|`, where `Zent` is the
  adjacency rule, `stepV` is the paper's step (between vertices of L(T), East or Southeast) and
  `pathsL u w` counts paths from u to w, defined by recursion on the first step (`nPaths`).
  `question_12_1_lozenge` is the same with lozenge steps (`stepL`); both follow from `main`,
  which holds for every step relation with the two facts above (`StepRule`).
  `LozengeDet.balanced_card`: `|A| = |E|` iff `|U| = |D|`, so the orderings exist exactly for
  balanced regions. `LozengeDet.jacobi` is the complementary minor identity (up to sign) for
  any integer matrix with an integer inverse. The Remark on constant signs is by hand.
* Computer checks ([scripts/cn3.py](scripts/cn3.py), [cn4.py](scripts/cn4.py), [check\_intended.py](scripts/check_intended.py)) agree: |det Z(T)| = |det N\_L(T)|
  (lozenge steps) in 2,818 random balanced subregions of T\_3 … T\_6, 400 of T\_6 … T\_9, and 400 random tileable
  regions of T\_4 … T\_8 (399 with nonzero determinant). The scripts reproduce the paper's
  Theorem 5.17 on random triangular regions and Example 5.6 (T\_6(x³, y⁴, z⁵), 10 tilings,
  det = 10). With the paper's steps, [scripts/vonly.py](scripts/vonly.py) found the same |det| in 216 random regions.

## Earlier work

* The paper itself proves the case of triangular subregions (Theorem 5.17, via resolution of
  punctures). Cook–Nagel, *Signed lozenge tilings* ([arXiv:1507.02507](https://arxiv.org/abs/1507.02507);
  Electron. J. Combin. 24(1) (2017) P1.9), repeats the definition of N(T) with paths in ℤ² and
  states the same theorem for every balanced subregion (its theorem on lattice path signs), so the
  region of Theorem 1 is a counterexample to that wording too. Counting paths inside L(T) repairs
  both. Its main results are for triangular regions and we found no problem with them there.
* No answer to Question 12.1 was found: OpenAlex lists six works citing the paper (Krattenthaler's
  plane-partition survey, Boij–Migliore–Miró-Roig–Nagel–Zanello, Di Gennaro–Ilardi,
  Cook–Migliore–Nagel–Zanello, Cook, Migliore–Miró-Roig–Murai–Nagel–Watanabe), none about this
  question; GitHub issue, code and README searches and indexes of AI-written preprints and results had nothing on it.
* The ingredients of Theorem 2 are classical (paths counted by (I − S)⁻¹, Jacobi's identity).
  The Remark compares the two signs through a permutation of the triangles, as the paper does
  in Section 5.3; its row count of z-lozenges makes that work for every region.
