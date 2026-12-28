# Simplices with nonobtuse k-faces: at most n − k obtuse dihedral angles per facet

**AI-assisted proof (Claude)**

## The conjecture

J. H. Brandts and A. Cihangir, *Geometric aspects of the symmetric inverse M-matrix problem*, Linear Algebra Appl. 506 (2016) 33–81 (arXiv 1512.02940), **Conjecture 3.25**. The same chapter is in Cihangir's thesis, *Nonobtuse simplices & special matrix classes* (University of Amsterdam, 2016), where its outline still announces "a conjecture about simplices with nonobtuse k-facets for other values of k" (Sec. 3.3.4).

> Let S be an n-simplex whose k-facets are all nonobtuse. Then:
> • each normal of S makes an obtuse angle with at most n − k of the other n normals;
> • S has at most ⌊½(n+1)(n − k)⌋ obtuse dihedral angles.
> If G is a vertex Gramian of S, consider the solutions x and y\_j of Gx = e and Gy\_j = e\_j. Then x has at most n − k negative entries and each y\_j has at most k + 1 positive entries.

The authors proved k = 2 (their Theorem 3.24) and k = n − 1 (Theorem 3.10). The case k = 1 is Fiedler's remark that a facet can be obtuse with at most n − 1 others, and k = n is trivial.

**Typo in the last line.** The entries of y\_j are q\_i·q\_j (i = 1..n), so its positive entries are the diagonal entry plus one per obtuse angle at facet F\_j against F\_1..F\_n. The first bullet therefore gives at most n − k + 1 positive entries, which matches their own k = n − 1 statement (Theorem 3.25 of Cihangir's thesis: each y\_j "has at most two positive entries"). Read literally, "k + 1" is false for k = 1: a 3-simplex can have a facet making obtuse angles with 2 others (with k = 1 there is no hypothesis), so y\_j has 3 > 2 positive entries. We prove the corrected form.

## Result

**Theorem.** Let 1 ≤ k ≤ n and let S be an n-simplex all of whose k-faces (faces with k + 1 vertices) are nonobtuse. Then every facet of S makes an obtuse dihedral angle with at most n − k of the other n facets. Consequently S has at most ⌊(n+1)(n−k)/2⌋ obtuse dihedral angles, and for every vertex Gramian G, x = G⁻¹e has at most n − k negative entries and each y\_j = G⁻¹e\_j has at most n − k + 1 positive entries.

## Notation (the paper's)

Vertices v\_0..v\_n, facet F\_j opposite v\_j. Inward normals q\_j (q\_j·(x − y) = 0 for x, y in F\_j and q\_j·(v\_j − y) > 0 for y in F\_j); any positive multiples give the same angles. The dihedral angle between F\_i and F\_j is π − ∠(q\_i, q\_j), so it is obtuse iff q\_i·q\_j > 0 (paper, Sec. 2.1). A simplex is nonobtuse if none of its dihedral angles is obtuse; a k-face is nonobtuse as a k-simplex in its own affine hull.

## Lemma 1 (the altitude foot)

Let T be a simplex with vertex w and opposite facet Φ, and let r be the orthogonal projection of w onto aff Φ, with barycentric coordinates r = Σ\_{u∈Φ} ρ\_u u (Σ ρ\_u = 1). For a vertex u of Φ, let q\_u be an inward normal of T to the facet opposite u, and put q\_w = w − r (an inward normal to Φ). Then

  q\_u · q\_w = −ρ\_u · q\_u·(u − w).

*Proof.* q\_u·(w − r) = Σ\_{t∈Φ} ρ\_t q\_u·(w − t). For t ≠ u both w and t lie in the facet opposite u, so the term is 0. The t = u term is ρ\_u q\_u·(w − u) = −ρ\_u q\_u·(u − w). ∎

Since q\_u·(u − w) > 0, the angle between the facets opposite u and opposite w is obtuse iff ρ\_u < 0, and right iff ρ\_u = 0. In particular (Fiedler; the paper's Theorem 2.4): **if T is nonobtuse, every vertex projects into the closed opposite facet** (all ρ\_u ≥ 0).

## Proof of the theorem

By relabelling it suffices to treat the facet F\_0. Let p be the foot of the altitude from v\_0 on aff F\_0 and write p = Σ\_{i=1}^n λ\_i v\_i with Σ λ\_i = 1. By Lemma 1 (T = S, w = v\_0), F\_0 and F\_i make an obtuse angle iff λ\_i < 0. Let N = {i ≥ 1 : λ\_i < 0} and P = {i ≥ 1 : λ\_i ≥ 0}; zero coordinates (right angles) are in P.

Suppose |N| ≥ n − k + 1, so |P| ≤ k − 1. Fix j ∈ N and choose A ⊆ {1..n} with P ∪ {j} ⊆ A ⊆ P ∪ N and |A| = k; this is possible because |P ∪ {j}| ≤ k ≤ n. Every index outside A (and ≠ 0) lies in N. Let π be the orthogonal projection onto aff{v\_a : a ∈ A}; it is an affine map.

1. **π(p) = π(v\_0).** v\_0 − p is orthogonal to aff F\_0, which contains aff{v\_a : a ∈ A}.
2. **π(v\_0) has nonnegative coordinates.** {v\_0} ∪ {v\_a : a ∈ A} is a k-face, so it is nonobtuse, and π(v\_0) is the foot of the altitude from v\_0 in it. By Lemma 1, π(v\_0) = Σ\_{a∈A} ρ\_a v\_a with all ρ\_a ≥ 0.
3. **The other vertices project into conv A.** For i ∉ A ∪ {0}, the set {v\_i} ∪ {v\_a : a ∈ A} is a k-face, so π(v\_i) = Σ\_{a∈A} μ^{(i)}\_a v\_a with μ^{(i)}\_a ≥ 0 and Σ\_a μ^{(i)}\_a = 1.
4. Since π is affine and Σ λ = 1,
   π(p) = Σ\_{a∈A} λ\_a v\_a + Σ\_{i∉A} λ\_i Σ\_{a∈A} μ^{(i)}\_a v\_a,
   and the weights again sum to 1. The points v\_a (a ∈ A) are affinely independent, so the coordinates are unique: ρ\_j = λ\_j + Σ\_{i∉A} λ\_i μ^{(i)}\_j.
5. **The contradiction.** λ\_j < 0 (j ∈ N), each λ\_i < 0 for i ∉ A, and μ^{(i)}\_j ≥ 0, so ρ\_j ≤ λ\_j < 0. This contradicts step 2.

Hence |N| ≤ n − k: F\_0 makes at most n − k obtuse dihedral angles. Summing over the n + 1 facets counts each obtuse angle twice, so there are at most (n+1)(n−k)/2 of them, hence at most the floor.

**Matrix form.** For the vertex Gramian G at v\_0 the paper's formula (9) and Proposition 2.2 give (G⁻¹)\_{ij} = q\_i·q\_j and (G⁻¹e)\_i = −q\_i·q\_0 for i, j ≥ 1. So the negative entries of x = G⁻¹e are the obtuse angles at F\_0 (at most n − k), and the positive entries of y\_j are the diagonal entry plus the obtuse angles of F\_j with F\_1..F\_n (at most 1 + (n − k)).

## Degenerate and boundary cases

- **Zero coordinates.** λ\_i = 0 means a right angle; such i are put in P, and the argument only uses λ\_i < 0 for i ∈ N, μ ≥ 0 and ρ ≥ 0, so zeros cause no trouble.
- **k = n.** Then A = {1..n}, π is the projection onto aff F\_0, π(p) = p, and step 5 has no i outside A: it says λ\_j = ρ\_j ≥ 0, i.e. a nonobtuse simplex has no obtuse angle (true by definition).
- **k = n − 1** (paper's Theorem 3.10: at most one obtuse angle per facet) and **k = 2** (Theorem 3.24: at most n − 2) are the cases |A| = n − 1 and |A| = 2 of the same argument.
- **k = 1.** Every edge is trivially nonobtuse; the bound n − 1 says some facet angle at F\_0 is nonobtuse, which the argument gives with |A| = 1 (π(v\_0) = v\_a has ρ\_a = 1).
- The faces used have exactly k + 1 vertices, so we never need Fiedler's theorem that faces of nonobtuse simplices are nonobtuse.

## Checks

- Random search (`checks/search.py`): hill-climbing in dimension 5 with all k-faces nonobtuse never found a facet with more than n − k obtuse angles (k = 2 and k = 3); the maximum approached the bound only through right angles.

## Lean

`lean/NonobtuseFaces.lean` (516 lines, Mathlib, standard axioms only: propext, Classical.choice, Quot.sound; no sorry, no native\_decide). Check with `lake env lean NonobtuseFaces.lean` inside a Mathlib project.

Definitions, for points `v : ι → V` in any real inner product space and a face given by a finset `T` of indices:
- `IsNormal v T i q`: q lies in the direction of the face T, is orthogonal to the facet of T opposite v\_i, and points into T (⟨q, v\_i − v\_b⟩ > 0 for the other vertices b).
- `dihedral q q' = π − angle q q'` (Mathlib's unoriented angle), as in the paper's Sec. 2.1.
- `Obtuse v T i j`: some inward normals of the facets opposite v\_i and v\_j have dihedral angle > π/2. `obtuse_iff` proves that the choice of normals does not matter (any two inward normals of one facet are positive multiples, `IsNormal.smul_eq`), and `exists_normal` that normals exist.
- `Nonobtuse v T`: no two facets of T make an obtuse angle.

Theorems (all with `AffineIndependent ℝ v`, `Fintype.card ι = n + 1`, `1 ≤ k ≤ n`, and every face with k + 1 vertices nonobtuse):
- `obtuse_card_le`: for each vertex j, at most n − k indices i ≠ j have the facets opposite j and i obtuse.
- `obtuse_pairs_card_le`: the number of obtuse pairs {i, j} is at most (n+1)(n−k)/2 (natural-number division, i.e. the floor).
- `gramian_x`: for the vertex Gramian G at v\_j (entries ⟨v\_a − v\_j, v\_b − v\_j⟩) and any x with Gx = e, x has at most n − k negative entries.
- `gramian_y`: for any y with Gy = e\_i, y has at most n − k + 1 positive entries.

Nothing is left by hand: the step from the geometry to barycentric coordinates and Gramians is proved (feet of perpendiculars via Mathlib's orthogonal projection, uniqueness of barycentric coordinates from affine independence).

## Earlier claims

No earlier proof was found (search of 28 December 2026). The search covered web search, GitHub, DataCite and Zenodo records, several collections of AI-written results, the authors' later papers, and the text of the works that OpenAlex lists as citing the paper (Brandts–Cihangir 2017 and 2018 on 0/1-simplices, Dellacherie–Martínez–San Martín 2020, Sun–Hu–Lan 2020, and a control textbook). We read the arXiv version (v1, the only one) and Cihangir's thesis up to the middle of its Section 3.3.3. We could **not** read the journal version in Linear Algebra Appl., the rest of the thesis (including Section 3.3.4, where the conjecture is announced), the book J. Brandts, S. Korotov and M. Křížek, *Simplicial Partitions with Applications to the Finite Element Method* (Springer, 2020), or the paper J. Brandts, A. Cihangir and M. Křížek, *Tight bounds on angle sums of nonobtuse simplices*, Appl. Math. Comput. 267 (2015). A later remark in one of these cannot be ruled out.
