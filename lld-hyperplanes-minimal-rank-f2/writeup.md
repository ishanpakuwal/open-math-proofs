# Hyperplanes of locally linearly dependent spaces over 𝔽₂ can have minimal rank 2n − 1

**AI-assisted proof (Claude)**

## The question

An operator space S ⊂ L(U, V) is *locally linearly dependent* (LLD) when every x ∈ U is
annihilated by some nonzero s ∈ S. mrk(T) is the least rank of a nonzero element of T.

* Meshulam–Šemrl (LAA 383, 2004), as Theorem 4.1 of de Seguins Pazzis, arXiv:1306.1845: if S is an
  (n+1)-dimensional LLD space and #K > n ≥ 2, then every hyperplane T of S has mrk(T) ≤ 2n − 2.
* arXiv:1306.1845, Section 4.4: "What can be said of the minimal rank in a hyperplane of an
  (n + 1)-dimensional LLD space when the underlying field has less than n + 1 elements? Although the
  upper bound 2n − 2 of Theorem 4.1 probably looks like a good candidate, it is currently out of our reach."
  Its Theorem 4.5 gives mrk(T) ≤ n(n+1)/2 over every field.
* C. de Seguins Pazzis, *On the minimal rank in non-reflexive operator spaces over finite fields*,
  LAA 462 (2014), arXiv:1406.3367, p. 4. He proves 2n − 2 for non-reflexive spaces over every field
  (Theorem 1.4), then writes: "We do not know whether the upper bound 2n − 2 in Theorem 1.4 holds for
  linear hyperplanes of locally linearly dependent spaces as well (with n ≥ 2)."

## Result

**Theorem.** Over K = 𝔽₂, for every n ≥ 2 there is an (n+1)-dimensional LLD space
S ⊂ L(𝔽₂^{2n}, 𝔽₂^{2n−1}) with a hyperplane T in which every nonzero operator has rank exactly 2n − 1.

So the answer is **no**: over 𝔽₂ the bound 2n − 2 fails for hyperplanes of LLD spaces for every n ≥ 2.
The non-reflexivity assumption in Theorem 1.4 really is needed. For n = 2 this attains the bound
n(n+1)/2 = 3 of Theorem 4.5 of arXiv:1306.1845. Fields 𝔽\_q with 2 < q ≤ n remain open.

## Construction

Let F = 𝔽\_{2^n}, U = F × F (dimension 2n), W = F/𝔽₂·1 (dimension n − 1), V = F × W (dimension 2n − 1),
and ψ : F → W the quotient map. For a ∈ F put

* L(a)(x, y) = (a x, ψ(a y + a² x)),
* g(x, y) = (y, 0),

and let T = {L(a) : a ∈ F} and S = T + 𝔽₂ g. Since squaring is additive in characteristic 2, a ↦ L(a) is 𝔽₂-linear.

1. **Ranks in T.** For a ≠ 0, L(a)(x, y) = 0 forces a x = 0, so x = 0, and then a y ∈ {0, 1}, so
   y ∈ {0, a⁻¹}. The kernel is the single line spanned by (0, a⁻¹), so rank L(a) = 2n − 1.
   In particular a ↦ L(a) is injective, and dim T = n.
2. **dim S = n + 1.** g(1, 0) = 0, while no nonzero L(a) kills (1, 0). So g ∉ T.
3. **S is LLD.** At (0, y) with y ≠ 0, the operator L(y⁻¹) gives (0, ψ(1)) = 0. At (x, y) with x ≠ 0,
   take a = y/x: (g + L(a))(x, y) = (y + a x, ψ(a y + a² x)) = (0, ψ(2y²/x)) = 0.

Geometrically: the kernels of g + L(a) are the lines y = a x of the Desarguesian spread of F², and
the remaining spread line x = 0 is covered point by point by the one-dimensional kernels of the
nonzero elements of T. In the [companion result on non-reflexive spaces](../nonreflexive-operator-spaces-minimal-rank-f2/writeup.md), an extra invertible
operator covered that line instead. Here T itself covers it, which lowers the target dimension by one.

## How it was found and checked

* A SAT search (checks/sat\_search.py) found an n = 2 example of 3 × 4 matrices
  (checks/sat\_example\_n2.txt; independent check in checks/verify.py). Its kernels form the spread of
  𝔽₂⁴ by five planes, one of them covered by the kernels of T. That pointed to the construction above.
* checks/constr2.py checks the construction exactly for n = 2, …, 6.

## Lean

lean/Hyp.lean (Lean 4.36 with Mathlib, standard axioms only, no native\_decide). It defines LLD and
"mrk(T) ≤ r" as in the papers, builds the construction on GaloisField 2 n for general n, and proves:

* `Hyp.exists_LLD_hyperplane`: for every n ≥ 2 there are finite-dimensional 𝔽₂-spaces U, V and
  T ≤ S ⊂ L(U, V) with dim S = n + 1, S LLD, dim T = n, and every nonzero f ∈ T of rank 2n − 1;
* `Hyp.answer`: the statement "every n-dimensional subspace of an (n+1)-dimensional LLD space over
  𝔽₂ has mrk ≤ 2n − 2" is false for every n ≥ 2.

`#print axioms Hyp.answer` shows propext, Classical.choice and Quot.sound only.

## Earlier work and claims

* The question, Theorem 1.4, Theorem 4.5 and the Meshulam–Šemrl theorem are as cited above.
* **The case n = 2 can be read off** de Seguins Pazzis's own classification of 3-dimensional minimal
  LLD spaces over 𝔽₂ (arXiv:1405.1575, Linear Multilinear Algebra 2015, Theorem 5.1). By our computation
  (checks/cls.py, from the matrix spaces as printed in the arXiv version), the last space listed in case (d)
  (dim U = 4, dim V = 3) has a hyperplane of minimal rank 3. The paper does not point this out, and the
  question was asked again afterwards with n ≥ 2. The new part is every n ≥ 3, with one explicit family.
* No earlier answer for general n was found (search of 28 December 2026). The author's later papers on the subject
  and the arXiv papers that cite arXiv:1306.1845 or its sequel arXiv:1306.5722 were searched by text. Web search, GitHub,
  DataCite and Zenodo records and several collections of AI-written results found nothing. Journal versions were not read.
