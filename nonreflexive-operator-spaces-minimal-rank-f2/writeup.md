# The bound 2n − 3 fails over 𝔽₂: non-reflexive operator spaces of minimal rank 2n − 2

**AI-assisted proof (Claude)**

## The question

C. de Seguins Pazzis, *On the minimal rank in non-reflexive operator spaces over finite fields*,
Linear Algebra Appl. 462 (2014) 126–132, arXiv:1406.3367.

Let U, V be vector spaces over a field K and S an n-dimensional subspace of L(U, V).
Its reflexive closure is R(S) = {g ∈ L(U, V) : ∀x ∈ U ∃f ∈ S, g(x) = f(x)}; S is
non-reflexive when R(S) ≠ S. mrk(S) is the least rank of a nonzero element of S.

* Theorem 1.4 of the paper: mrk(S) ≤ 2n − 2 for every non-reflexive S, over every field.
* Theorem 1.2 (from Theorem 6.1 of arXiv:1306.1845): if K is finite and #K > n ≥ 3, then mrk(S) ≤ 2n − 3.
* The paper (p. 4): "We do not know whether the upper bound 2n − 3 holds for arbitrary finite fields when n ≥ 3."

## Result

**Theorem.** Over K = 𝔽₂, for every n ≥ 2 there is a non-reflexive n-dimensional operator space
S ⊂ L(𝔽₂^{2n−2}, 𝔽₂^{2n−2}) in which every nonzero operator is invertible, so mrk(S) = 2n − 2.

So the answer is **no** for 𝔽₂ and every n ≥ 3: Theorem 1.4 is optimal over 𝔽₂, and the condition
#K > n in Theorem 1.2 cannot be dropped. Fields 𝔽\_q with 2 < q ≤ n (for example 𝔽₃ with n = 3) remain open.

## Construction

Let k = n − 1, F = 𝔽\_{2^k}, and U = V = F × F (dimension 2k = 2n − 2 over 𝔽₂). For a ∈ F put

* L(a)(x, y) = (a x, a y + a² x),
* M(x, y) = (y, x),
* g(x, y) = (y, 0).

Since a ↦ a² is additive in characteristic 2, and c² = c for c ∈ 𝔽₂, the map
Φ(a, c) = L(a) + cM is 𝔽₂-linear from F × 𝔽₂ to L(U, V). Let S be its image.

1. **Every nonzero element is invertible.** If c = 0 and a ≠ 0, then L(a)(x, y) = 0 forces x = 0, then y = 0.
   If c = 1 and (L(a) + M)(x, y) = 0, then y = a x from the first coordinate, and the second becomes
   a²x + a²x + x = x = 0, so x = y = 0. Hence Φ is injective, dim S = k + 1 = n, and every nonzero element
   of S has rank 2n − 2.
2. **g ∈ R(S).** At (x, y) with x ≠ 0 take a = y/x: L(a)(x, y) = (y, a y + a² x) = (y, 0) = g(x, y), since
   a y = a² x and 2 = 0. At (0, y), M(0, y) = (y, 0) = g(0, y).
3. **g ∉ S.** g ≠ 0 but g(1, 0) = 0, while every nonzero element of S is injective.

Geometrically: the coset g + S consists of the maps t\_a = g + L(a) with kernel the line y = a x, and
g + M with kernel x = 0. These kernels are the lines of the Desarguesian spread of F², which cover U.

## How it was found and checked

* A SAT search over 𝔽₂ first found an n = 3 example with 4 × 4 matrices (checks/check.py verifies it).
  Its coset kernels split 𝔽₂⁴ ∖ 0 into four planes and three lines, which pointed to the spread construction above.
* checks/constr.py builds the general construction over 𝔽\_{2^{n−1}} and checks it exactly for n = 2, …, 6.

## Lean

lean/Refl.lean (225 lines, Lean 4.36 with Mathlib, standard axioms only, no native\_decide).
It defines R(S), non-reflexivity and "mrk(S) ≤ r" exactly as in the paper, builds the construction on
GaloisField 2 (n − 1) for general n, and proves:

* `Refl.exists_nonreflexive_full_rank`: for every n ≥ 2 there are finite-dimensional 𝔽₂-spaces U, V and
  S ⊂ L(U, V) with dim S = n, S non-reflexive, and every nonzero f ∈ S of rank 2n − 2;
* `Refl.answer`: for every n ≥ 2 the statement "every non-reflexive n-dimensional S over 𝔽₂ has
  mrk(S) ≤ 2n − 3" is false.

`#print axioms` shows propext, Classical.choice and Quot.sound only.

## Earlier work and claims

* Theorems 1.2 and 1.4 and the question are de Seguins Pazzis's. The lower bound n (from division algebras)
  is due to Meshulam and Šemrl, as the paper recalls; for n = 2 the bound 2n − 2 was already known to be optimal.
* No earlier answer to the question was found (search of 28 December 2026). The author's later papers on reflexivity,
  range-compatible maps and locally linearly dependent operators, and the arXiv papers that cite the source, were
  searched by text. Web search, GitHub, DataCite and Zenodo records and several collections of AI-written results
  found nothing.
* The closest known examples are in de Seguins Pazzis, *LDB division algebras* (arXiv:1312.7800). They reach rank
  2n − 2 over some infinite fields. The construction here has a similar shape but does not come from such an algebra:
  it uses that a ↦ a² is additive and that every scalar in 𝔽₂ equals its own square.
* The journal version of the source was not read; arXiv has only v1.
