# Zhang and Lin's question: −1 is always a simple distance eigenvalue of the trees in T(4n+2)

**AI-assisted proof (Claude)**

**Status:** proved, with a complete Lean 4 proof (no `sorry`, standard axioms only).

## The question

Yuke Zhang and Huiqiu Lin, *Graphs with three distinct distance eigenvalues*, [arXiv:2112.10375](https://arxiv.org/abs/2112.10375) (December 2021; published in Applied Mathematics and Computation, 2023), define a family of trees:

- T(2) = {P₂}.
- T(4n+2) is the set of trees obtained from a tree T′ in T(4n−2) by joining an end vertex of a new path P₄ to any vertex of T′.

So T(6) = {P₆}, and in general these are the trees built from one edge by gluing on 4-vertex paths one at a time, anywhere.

Their Theorem 1.5 shows that −1 is an eigenvalue of the distance matrix D(T) of every T in T(4n+2). At the end of Section 4 they ask:

> For any n ∈ ℕ and tree T ∈ T(4n+2), is it right that the multiplicity of −1 as an eigenvalue of D(T) is one?

They answer it only for paths P₄ₙ₊₂.

## Theorem

Yes. For every n ≥ 0 and every T ∈ T(4n+2), −1 is an eigenvalue of D(T) of multiplicity exactly one.

## Notation

T is a tree on n vertices (here n means the number of vertices). L is its Laplacian, and τ = 2·**1** − (degree vector), so Σᵥ τᵥ = 2. The Graham–Lovász theory of tree distance matrices gives two identities (both also checked by the induction in Lean for this family):

- (G1) L·D = τ**1**ᵀ − 2I.
- (G2) D·τ = (n−1)**1**.

## Step 1: ker(D + I) = ker M, where M = L − 2I − (1/(n−1))ττᵀ

Suppose Dx = −x. Applying L and using (G1) gives (τ**1**ᵀ − 2I)x = −Lx, so (L − 2I)x = −(**1**ᵀx)τ. Applying τᵀ to Dx = −x and using (G2) with the symmetry of D gives (n−1)**1**ᵀx = −τᵀx. Hence (L − 2I)x = (τᵀx/(n−1))τ, that is, Mx = 0.

Conversely, suppose (L − 2I)x = cτ with c = τᵀx/(n−1). Transposing (G1) gives DL = **1**τᵀ − 2I. Applying D gives **1**(τᵀx) − 2x − 2Dx = c(n−1)**1** = (τᵀx)**1**, so Dx = −x.

## Step 2: a rank-one lemma

Let K = ker(L − 2I). Suppose that:

- K = span{z} with z ≠ 0,
- τᵀz = 0, and
- some y solves (L − 2I)y = τ, with F := τᵀy ≠ n − 1.

Then ker M = K, which is one-dimensional.

*Proof.* z ∈ ker M because τᵀz = 0. Now take x ∈ ker M, so (L − 2I)x = cτ with c = τᵀx/(n−1). Then x − cy ∈ K, so x = cy + tz, and τᵀx = cF. Hence c(n−1) = cF, which forces c = 0, so x = tz. ∎

(Since τ ⊥ K, F does not depend on which solution y is chosen.)

## Step 3: attaching a pendant P₄ changes nothing on the Laplacian side

Let T′ be T with a path a₁a₂a₃a₄ attached by the edge va₁. Fix a scalar c and look at solutions of (L′ − 2I)x′ = cτ′. Note that τ′ = τ on the old vertices except τ′ᵥ = τᵥ − 1, and τ′ = (0, 0, 0, 1) on a₁, a₂, a₃, a₄.

- The equations at a₄, a₃, a₂, a₁ force the path values (x′(a₁), …, x′(a₄)) = (c + xᵥ, −xᵥ, −c − xᵥ, xᵥ).
- With these values, the equation at v becomes exactly the old equation of T at v.
- The equations at the other old vertices are unchanged.

So restriction to T is a bijection from the solutions on T′ to the solutions on T, for every c. Also τ′ᵀx′ = τᵀx − xᵥ + x′(a₄) = τᵀx.

Consequences:

- dim K(T′) = dim K(T) (take c = 0).
- τ′ ⊥ K(T′) if and only if τ ⊥ K(T).
- The equation (L′ − 2I)y′ = τ′ is solvable whenever (L − 2I)y = τ is, with the same value F (take c = 1).

## Step 4: induction

For P₂ we have K = span{(1, −1)}, τ = (1, 1), τᵀz = 0, y = (−½, −½) and F = −1.

By Step 3, every T ∈ T(4n+2) has dim K = 1, τ ⊥ K and F = −1. Since n − 1 ≥ 1 > −1 = F, Step 2 gives that ker M is one-dimensional, and Step 1 gives dim ker(D + I) = 1. ∎

## Remarks

- The proof shows more. Attaching pendant P₄'s anywhere, to any starting tree T₀, preserves the multiplicity of the Laplacian eigenvalue 2, whether τ is orthogonal to that eigenspace, and the number F. So the multiplicity of −1 as a distance eigenvalue is the same for all trees built this way from T₀, except possibly for the single vertex count n at which F(T₀) = n − 1.
- The argument also re-proves Zhang and Lin's Theorem 1.5. The vector z extends along each new path as (zᵥ, −zᵥ, −zᵥ, zᵥ), which is their eigenvector.

## Verification

- **Lean 4 (Mathlib v4.36.0):** [TreeMinusOne.lean](TreeMinusOne.lean). The final theorem is `TreeMinusOne.zhang_lin`, and `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`.
  - The family is defined inductively (`GoodD`), together with the adjacency matrix and the distance matrix. The new path's distances are d(i, aₖ) = d(i, v) + k + 1 and d(aₖ, aₗ) = |k − l|.
  - Lean proves (G1), (G2) and the symmetries by induction, then Steps 1 to 4. The conclusion is that the solutions of Dx = −x form exactly a one-dimensional space over ℝ (`distance_minus_one_simple`).
  - The only modelling step is that these recursively defined matrices are the tree's adjacency and distance matrices. check.py confirms this against breadth-first distances on random trees.
- **Numerics:**
  - [exhaustive.py](exhaustive.py) runs every tree of T(4n+2) up to 22 vertices, up to isomorphism: 1, 3, 15, 91 and 620 trees for 6, 10, 14, 18 and 22 vertices. In every case −1 has multiplicity 1.
  - [check.py](check.py) runs 400 random trees up to 26 vertices and checks D⁻¹ = −½L + ττᵀ/(2(n−1)), dim K = 1, τᵀz = 0 and F = −1.

## Prior-art check (2026-12-26)

The question has been open since December 2021. I found no answer:

- Extended web searches with several phrasings, including the multiplicity of −1, T(4n+2), and Laplacian eigenvalue 2.
- GitHub code and issue search for the arXiv id and key phrases, including the AI "solved-conjectures" catalogues.
- A Zenodo API search.
- A look at the papers that cite it and appear in the searches.

I could not read the journal version of the paper, so I have not checked whether it changed the question. The Graham–Lovász identities (G1) and (G2) are classical (Graham and Lovász 1978; Bapat). The reduction of the multiplicity of −1 in D to the Laplacian eigenvalue 2 is routine given them. What is new here is the invariance under attaching a P₄ and its consequence for this family.

## Lean check

File: [TreeMinusOne.lean](TreeMinusOne.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean TreeMinusOne.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** the whole theorem, for actual graphs. `Family` is the family T(2) ∪ T(6) ∪ ⋯ up to isomorphism, `family_isTree` says that its members are trees, and `zhang_lin` says that the eigenspace of −1 of the distance matrix (with Mathlib's graph distance) has dimension exactly 1.
- **Assumed:** nothing beyond Mathlib.
- **By hand only:** nothing in the theorem.
