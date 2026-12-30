# Invertibility is not enough for generalized symmetric word equations

**AI-assisted proof (Claude)**

## The question

Hillar and Johnson, *Symmetric word equations in two positive definite letters*, Proc. Amer. Math. Soc. 132 (2004) 945–953 (arXiv math/0209399), Section 7.

For invertible n×n matrices C₁, …, C\_m and positive integers p\_i, they call
  W(A; C₁, …, C\_m) = A^{p₁} C₁ A^{p₂} C₂ ⋯ C₂\* A^{p₂} C₁\* A^{p₁}
a *generalized symmetric word*. A matrix C is *completely invertible* if 0 ∉ F(C) = {x\*Cx : x\*x = 1}. Their Theorem 7.1 says that for completely invertible C₁, …, C\_m, the equation W(A; C₁, …, C\_m) = P has a positive definite solution A for every positive definite P. They then write:

> We have no example showing that complete invertibility cannot be replaced by invertibility.

## Answer: an example

Let n = 2, m = 1, p₁ = 1, p₂ = 2 and
  σ = [[0, 1], [1, 0]],  P = diag(1, 4).
σ is invertible (σ² = I), but it is not completely invertible: for x = (1, i)/√2, x\*σx = 0.

**Theorem.** A σ A² σ\* A = diag(1, 4) has no positive definite solution A. The same holds for real symmetric A, as a special case.

*Proof.* Write A = [[a, w], [w̄, d]] with a, d > 0 and w = b + iz. Since σ\* = σ, a direct computation gives
  W₁₁ − W₂₂ = 4b²(a² − d²),  W₁₂ = 2b(a + d)(ad + w²).
* If b = 0, then W₁₁ = W₂₂, which is impossible for diag(1, 4).
* If b ≠ 0, then W₁₂ = 0 forces ad + w² = 0. Its imaginary part 2bz must vanish, so z = 0. Its real part is then ad + b² > 0, a contradiction. ∎

**Why it fails.** The map A ↦ W(A; σ) is not proper: A = diag(L, 1/L) gives W = I for every L > 0. So the degree argument behind such existence theorems breaks down. In fact the image of W misses every diagonal matrix that is not a multiple of I.

## A positive complement (by hand, not in Lean)

**Proposition.** Let m = 1, and let p₁, p₂ > 0 be exponents, either positive integers or positive reals (with A^p defined by functional calculus), such that p₂ < 2p₁. Then for every invertible C, A^{p₁} C A^{p₂} C\* A^{p₁} = P is solvable for every positive definite P. So the example above sits exactly on the borderline p₂ = 2p₁.

*Proof sketch.* This is the Brouwer-degree method of Armstrong and Hillar. Join C to I by a path C\_s in GL\_n(ℂ), which is connected. The maps F\_s(A) = A^{p₁} C\_s A^{p₂} C\_s\* A^{p₁} act on the open cone of positive definite matrices, and at s = 1 the map is A ↦ A^{2p₁+p₂}, a homeomorphism. It is enough to show that the homotopy is proper.

Let L and l be the largest and smallest eigenvalues of A, and let c ≤ σ\_min(C\_s) ≤ σ\_max(C\_s) ≤ c′ along the path. From c² l^{p₂} A^{2p₁} ≤ W ≤ c′² L^{p₂} A^{2p₁} we get
* λ\_max(W) ≥ c² l^{p₂} L^{2p₁}, and
* λ\_min(W) ≤ c′² L^{p₂} l^{2p₁}.

So λ\_max(W)/λ\_min(W) ≥ (c/c′)² (L/l)^{2p₁−p₂}. If W stays in a compact set, L/l is therefore bounded. Moreover det W = det(A)^{2p₁+p₂} |det C\_s|², so det A is bounded above and away from 0. Hence A stays in a compact set, the degree stays nonzero, and every P is attained. ∎

## What remains open

* For m = 1 and p₂ > 2p₁ we do not know whether invertibility suffices, because the estimate above gives no bound there. For σ the diagonal matrices A give diag(a²dᵖ, d²aᵖ), which reaches every diagonal matrix. That only shows σ gives no diagonal obstruction. It is no evidence that every P is reached.
* For m ≥ 2 we do not know which invertible C\_i work.

## Lean

`lean/HillarJohnsonWord.lean` (Lean 4.36.0 with Mathlib; 114 lines) depends only on the standard axioms (propext, Classical.choice, Quot.sound) and compiles cleanly against Mathlib in under a minute.

`HJWord.hillar_johnson_invertible_not_enough` states, for complex 2×2 matrices:
* σ is a unit;
* some unit vector x has star x ⬝ᵥ (σ \*ᵥ x) = 0;
* P is positive definite;
* there is no A with A.PosDef and A \* σ \* A² \* σᴴ \* A = P.

Positive definiteness is Mathlib's `Matrix.PosDef`. The positive complement is not formalized.

## Checks

`check.py` (sympy, numpy, scipy):
* verifies the two exact formulas and the non-properness family;
* least squares on A σ A² σ A = diag(1, 4) stalls at residual 1;
* random targets are solved to 10⁻⁹ for p₂ < 2p₁, with σ and with a non-normal C such that 0 ∈ F(C).

## Earlier claims

We found no earlier answer. We checked the 22 works that OpenAlex lists as citing the paper, by title, and read the closest ones:
* Armstrong–Hillar, J. London Math. Soc. 2007 (arXiv math/0507306), treats positive definite letters only and settles the uniqueness question;
* Lawson–Lim, LAA 2006, uses positive definite letters only;
* Netzer–Thom, Bull. LMS 2017 (arXiv 1608.04204), studies self-adjoint (not positive definite) solutions of matrix polynomial equations, a different question.

We also searched GitHub issues, repository READMEs and code for the arXiv id, "symmetric word equation" and the author names, and checked the indexes of AI-written preprints and results. The counterexample is elementary, so an expert may know it.
