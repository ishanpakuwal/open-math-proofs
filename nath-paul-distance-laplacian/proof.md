# The Nath–Paul conjecture: the top eigenvector of a tree's distance Laplacian behaves like a Fiedler vector

**AI-assisted proof (Claude)**

**Status:** proved, with a complete Lean 4 proof, a proof by hand and computer checks.

## The conjecture

Let T be a tree on n ≥ 3 vertices with distance matrix D = (d_ij) and transmissions t_i = Σ_j d_ij. The distance Laplacian is D^L = diag(t) − D, and λ denotes its largest eigenvalue.

Nath and Paul (*On the distance Laplacian spectra of graphs*, Linear Algebra Appl. 460 (2014) 97–110) conjectured that an eigenvector of λ behaves like a Fiedler vector of the ordinary Laplacian. Bapat (*Monotonicity properties of certain Laplacian eigenvectors associated with trees*, [arXiv:1411.0210](https://arxiv.org/abs/1411.0210), 2014) stated it precisely and proved it for paths. He also proposed a more general version (his Conjecture 2) for other matrices that grow with distance. Precisely, every eigenvector f of λ should satisfy one of:

- **Case (i):** f(v) ≠ 0 for every v. Then there is a unique edge u₁u₂ with f(u₁) > 0 > f(u₂). The values increase along every path that starts at u₁ and avoids u₂, and decrease along every path that starts at u₂ and avoids u₁.
- **Case (ii):** f(v) = 0 for some v. Then there is a unique vertex u with f(u) = 0 that is adjacent to a vertex where f is nonzero. Along every path that starts at u, the values increase, decrease, or are identically zero.

## Theorem

For every tree T on n ≥ 3 vertices, **every** eigenvector of the largest eigenvalue of D^L satisfies Case (i) or Case (ii).

This covers the distance-matrix case of Bapat's Conjecture 2, which is the Nath–Paul conjecture. Bapat's general version for other matrices is false: see the companion write-up `../bapat-monotone-laplacian-conjectures/writeup.md` (4-vertex counterexample, checked in Lean, and a natural 11-vertex one with entries 1/distance). So the distance matrix itself matters in the proof below: Facts 1 to 3 and the branch matrix use its additive structure along paths.

Gupta, Lather and Balaji (Archiv der Mathematik 126 (2026) 483–491) proved, for the resistance Laplacian, that the sets {f ≥ 0} and {f ≤ 0} induce connected subgraphs. On a tree the resistance Laplacian equals D^L, so that is the weaker, Fiedler-type connectivity statement. The theorem here gives the full monotone structure.

## Notation and three basic facts

Fix an eigenvector f with D^L f = λf. Since D^L **1** = 0 and λ > 0, we have Σ f = 0. Put g_i := (λ − t_i) f_i. Since (D^L f)_i = t_i f_i − (Df)_i = λ f_i, we get **(Df)_i = −g_i**.

For an ordered pair (p, c) of adjacent vertices, the *branch* Br(p→c) = B is the vertex set of the component of T − pc that contains c. In other words, B is the set of vertices closer to c than to p. For w ∈ B, let B_w be the set of vertices of B below w, as seen from c (so B_c = B). Write S(X) := Σ_{x∈X} f_x.

**Fact 1 (λ is large).** For every vertex u, λ ≥ t_u · n/(n−1) > t_u.

*Proof.* Take the Rayleigh quotient of x = e_u − **1**/n, which is orthogonal to **1**: it is t_u/(1 − 1/n). ∎

**Fact 2 (edge relation).** For every edge pc, g_c − g_p = 2 S(Br(p→c)).

*Proof.* d_pj − d_cj equals +1 if j ∈ B and −1 otherwise. So (Df)_p − (Df)_c = S(B) − S(V∖B) = 2S(B), using Σ f = 0. ∎

Also, for every edge pc we have t_p − t_c = |B| − (n − |B|) = 2|B| − n.

**Fact 3 (quadratic form).** For x ⊥ **1**,

  λ|x|² − xᵀD^L x = Σ_i (λ − t_i) x_i² − 2 Σ_{edges e} S_e(x)² ≥ 0,

where S_e(x) is the sum of x over one side of e. Since Σ x = 0, the choice of side does not matter.

*Proof.* d_ij = Σ_e [e separates i and j]. So xᵀDx = Σ_e 2 S_e(x)·(−S_e(x)), and xᵀD^L x = Σ t_i x_i² − xᵀDx. The inequality holds because λ is the largest eigenvalue. ∎

## The branch matrix and its Perron value

For a branch B = Br(p→c), let M_B be the B×B matrix with M_B(w, y) = the number of vertices common to the paths c→w and c→y. Equivalently, M_B(w, y) = #{x ∈ B : w, y ∈ B_x}. All its entries are ≥ 1 and it is positive semidefinite, since yᵀM_B y = Σ_{x∈B} S_y(B_x)².

Define μ(p→c) := the largest eigenvalue of diag(t_B) + 2M_B. This is a positive irreducible matrix, so μ is a simple eigenvalue with a positive Perron vector z_B. Note that μ(p→c) ≥ t_w + 2 for every w ∈ B.

**Lemma 1 (branch equation).** If B = Br(p→c), then Q_B f_B = g_p **1**, where Q_B := diag(λ − t_w)_{w∈B} − 2M_B.

*Proof.* Summing Fact 2 along the path p, c, …, w gives g_w = g_p + 2 Σ_{x on the path c..w} S(B_x) = g_p + 2 (M_B f_B)_w. Also g_w = (λ − t_w) f_w. ∎

**Lemma 2 (monotone inclusion).** If Br(a→b) ⊊ Br(p→c), then μ(a→b) < μ(p→c).

*Proof.* Let B′ = Br(a→b) ⊂ B = Br(p→c). For w, y ∈ B′, the paths from c to w and to y both pass through b, so M_B(w, y) = M_{B′}(w, y) + d(c, b). Hence diag(t_{B′}) + 2M_{B′} ≤ (diag(t_B) + 2M_B)[B′] entrywise. The Perron root of a nonnegative irreducible matrix strictly increases when we pass to a proper principal superset or increase entries. ∎

**Lemma 3 (light branches).** Let B = Br(p→c) with μ(p→c) < λ. Then f_B = g_p h_B for a vector h_B > 0. If f_p = 0, then f ≡ 0 on B. If f_p > 0, then f > 0 on B, f_c > f_p, and f_{w′} > f_w for every w ∈ B and child w′ of w. That is, f strictly increases along every path from p into B. The case f_p < 0 is symmetric.

*Proof.*

1. Write Q_B = λI − (diag(t_B) + 2M_B). Since λ > μ, Q_B is positive definite, and Λ := diag(λ − t_w) > 0 because λ > μ ≥ t_w + 2. Write Q_B = Λ^{1/2}(I − 2N)Λ^{1/2} with N = Λ^{−1/2}M_BΛ^{−1/2}, which has positive entries. Positive definiteness gives ρ(2N) < 1, so (I − 2N)^{−1} = Σ_k (2N)^k has positive entries. Hence Q_B^{−1} > 0 entrywise, and by Lemma 1, f_B = g_p Q_B^{−1}**1**. Since λ > t_p, sign(g_p) = sign(f_p).
2. Monotonicity: let w′ be a child of w, where w ∈ B ∪ {p} and w′ = c when w = p, and let B′ = B_{w′}. We argue bottom-up, so f ≥ f_{w′} on B′ by induction and S(B′) ≥ |B′| f_{w′}. Suppose f_w ≥ f_{w′} > 0. Fact 2 gives (λ − t_{w′}) f_{w′} − (λ − t_w) f_w = 2S(B′) ≥ 2|B′| f_{w′}. Since (λ − t_w) f_w ≥ (λ − t_w) f_{w′}, this gives λ − t_{w′} − 2|B′| ≥ λ − t_w, that is, t_w − t_{w′} ≥ 2|B′|. But t_w − t_{w′} = 2|B′| − n. This is a contradiction. ∎

**Lemma 4 (two heavy branches).** Let X = Br(p→c) and Y = Br(q→c′) be disjoint and not complementary, so X ∪ Y ≠ V. If μ_X ≥ λ and μ_Y ≥ λ, then μ_X = μ_Y = λ and d(c, c′) = 2.

*Proof.*

1. Disjointness and non-complementarity force p ∉ Y and q ∉ X. So the c–c′ path is c, p, …, q, c′ and d(c, c′) ≥ 2.
2. Let x = α z_X on X, β z_Y on Y and 0 elsewhere, with α s_X + β s_Y = 0, where s = Σz > 0. Then x ⊥ **1**, with α, β ≠ 0.
3. In Fact 3, the edges with S_e ≠ 0 are of three kinds. The edges of X ∪ {pc} contribute α² z_Xᵀ M_X z_X in total. The edges of Y ∪ {qc′} contribute β² z_Yᵀ M_Y z_Y. The d(c, c′) − 2 edges strictly between pc and qc′ on the path each have S_e = α s_X.
4. Therefore 0 ≤ λ|x|² − xᵀD^L x = α²(λ − μ_X)|z_X|² + β²(λ − μ_Y)|z_Y|² − 2α² s_X² (d(c, c′) − 2).
5. Every term on the right is ≤ 0, so all of them vanish. ∎

## Proof of the theorem

Call the arc p→c **heavy** if μ(p→c) ≥ λ, and **light** otherwise.

1. **Every vertex has a heavy out-arc.** If all branches at u were light, Lemma 3 would give f = g_u h_B on each branch B at u. Then 0 = Σ f = f_u (1 + (λ − t_u) Σ_B **1**ᵀh_B), which forces f_u = 0 and then f ≡ 0. That is impossible.
2. **Doubly heavy edges.** Since there are n vertices and only n − 1 edges, some edge uv has both arcs heavy. Call such an edge doubly heavy, and let H be the set of doubly heavy edges.
3. **H is a single edge or a star.** Suppose ab and cd are disjoint doubly heavy edges, with b and c the nearest ends, so the path is a, b, …, c, d. Then Br(b→a) and Br(c→d) are disjoint, non-complementary and heavy, and d(a, d) ≥ 3. That contradicts Lemma 4. So any two edges of H share a vertex. A tree has no triangles, so H is a single edge or a star.
4. **Arcs leaving H are light.** Let x be an end of an edge xy ∈ H and let w ∉ {y} be another neighbour of x.
   - Br(w→x) ⊋ Br(x→y), so by Lemma 2 the arc w→x is heavy.
   - Since xw ∉ H (when x is the star centre or an end of the single edge), the arc x→w is light.
   - Arcs pointing away from H deeper inside a branch are light by Lemma 2, because their branches are proper subsets of light branches.

**Case A: H = {uv}.** All branches at u other than Br(u→v) are light, and so are all branches at v other than Br(v→u).

- By Lemma 3, f = g_u h on the former and f = g_v h′ on the latter. So 0 = Σ f = f_u c_u + f_v c_v with c_u, c_v > 0 (using Fact 1).
- f_u = f_v = 0 would give f ≡ 0. So f_u and f_v are nonzero with opposite signs, say f_u > 0 > f_v.
- By Lemma 3, f is positive and strictly increasing along every path from u that avoids v, and negative and strictly decreasing from v. This is Case (i) with characteristic edge uv.

**Case B: H is a star with centre u and leaves c₁, …, c_k, k ≥ 2.**

- By Lemma 4 applied to Br(u→c_i) and Br(u→c_j), every μ(u→c_i) = λ.
- Then Q_{B_i}(λ) is singular, positive semidefinite, with kernel spanned by the positive vector z_{B_i}. Lemma 1 gives Q_{B_i} f_{B_i} = g_u **1**. Pairing with z_{B_i} gives g_u (**1**ᵀz_{B_i}) = 0, so g_u = 0 and f_u = 0.
- Hence f_{B_i} = a_i z_{B_i} for a scalar a_i: each such branch is either identically zero or of constant sign.
- The bottom-up argument of Lemma 3 (with f_u = g_u = 0) shows that |f| strictly increases along paths from u into each branch with a_i ≠ 0.
- The other branches at u are light, with g_u = 0, so by Lemma 3 f ≡ 0 on them.
- Since f ≠ 0, some a_i ≠ 0. Every vertex with f = 0 lies in a zero branch or is u. Inside a zero branch, the neighbours of such a vertex are also zero or u. So u is the unique zero vertex adjacent to a nonzero vertex. This is Case (ii).

This proves the theorem. The argument never assumes that λ is a simple eigenvalue, so it applies to every eigenvector. For a star, the top eigenvalue is multiple, and its eigenvectors fall into Case B. ∎

## Checks

- [check.py](check.py) (helper: [fiedler_check_helpers.py](fiedler_check_helpers.py)) covers every tree up to 12 vertices (985 trees from 3 to 12 vertices) (run as `python3 check.py 12`; output in check_output_n12.txt). For a multiple top eigenvalue it tests 5 random vectors from the eigenspace. In every case it confirms:
  - Case (i) or Case (ii) holds;
  - Fact 1;
  - the branch equation Q_B f_B = g_p **1** on every branch.
- Separately, the computed top eigenvector satisfies Case (i) or Case (ii) for every tree up to 15 vertices (7,741 trees at n = 15).
- Numerically, the doubly heavy edges always form a single edge (Case A) or a star with all outward Perron values equal to λ (Case B), as the proof predicts.

## Prior-art check (2026-12-26)

The conjecture has been open since 2014. I searched:

- extended web searches for "Nath and Paul conjecture", distance Laplacian with Fiedler or characteristic edge, and similar phrasings;
- GitHub code and issue search, including the AI "solved-conjectures" catalogues;
- Zenodo;
- the papers that cite arXiv:1411.0210 and that I could find.

The closest result is Gupta–Lather–Balaji 2026, which proves the connectivity of the sign sets but not monotonicity. Deshpande and Lather (arXiv:2609.04768, September 2026) still describe the tree case only through that connectivity result. I found no proof of the monotone Case (i)/(ii) statement.

## Lean check

File: [NathPaul.lean](NathPaul.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean NathPaul.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** the whole conjecture. `nath_paul` says that for a tree on at least two vertices every eigenvector of the largest eigenvalue of the distance Laplacian satisfies Case (i) or Case (ii), with the monotone paths and the uniqueness included. `not_both` says that the cases exclude each other.
- **Assumed:** nothing beyond Mathlib. The Lean proof uses signs of quadratic forms in place of Perron values, so it does not need Lemma 2.
- **By hand only:** nothing in the theorem.
