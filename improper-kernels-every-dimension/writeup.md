# Three improper Gaussian process kernels are valid in every dimension

**AI-assisted proof (Claude)**

**Lean status:** complete for the conjecture, with the kernels as the paper defines them (eq. (24) and the convolution (28)). Only the step from the convolutions to the closed forms (29) and (30) is by hand.

## The problem

L. Ambrogioni, *Stationarity without mean reversion in improper Gaussian processes* (ICML 2024, arXiv 2310.02877v2), uses kernels that are only *conditionally positive definite* (Definition 5.1): Σ u\_i u\_j s(x\_i, x\_j) ≥ 0 for all finite sets of points and all weights with Σ u\_i = 0. The paper proves this in one dimension for

- the **Smooth Walk** −r tanh(r/l),
- the **Gaussian Walk** and **Matérn Walk** −∫\_ℝ |w| k(r−w) dw, with k a Gaussian or a Matérn kernel of length scale l.

Supplement F says: "we conjecture that the Smooth Walk, Gaussian Walk and Matérn Walk kernels introduced in section 9 are valid improper covariance functions for any dimensionality, meaning that they respect Def. 5.1. Unfortunately, we were not able to prove this conjecture." Here r = ‖x − y‖. The paper tested it numerically.

## Result

**The conjecture is true for all three families**, in every dimension and in every real inner product space, for every l > 0 and every Matérn smoothness ν > 0. More generally:

**Theorem.** Let k(t) = ∫ e^{−σt²} dμ(σ) with μ a finite measure on (0,∞), and suppose |w|k(w) is integrable. Then −∫ |w| k(r−w) dw, at r = ‖x − y‖, is conditionally positive definite in every dimension.

By Schoenberg's theorem, such k (with a possible atom at σ = 0, which integrability excludes) are exactly the continuous isotropic kernels valid in every dimension. So the convolution construction of the paper turns any such kernel into an improper one that is also valid in every dimension.

The method is classical (Schoenberg's Gaussian mixtures), and the proof is short.

## Proof

Fix points x\_i and weights with Σ u\_i = 0, and put r\_ij = ‖x\_i − x\_j‖. Two facts are used throughout. First, Σ u\_i u\_j e^{−c r\_ij²} ≥ 0 for c ≥ 0. Second, Σ u\_i u\_j C = 0 for a constant C.

**Smooth Walk.** The partial fractions of tanh are

  tanh r = Σ\_{m≥0} 8r/(4r² + a\_m), a\_m = π²(2m+1)².

Hence −r tanh r = Σ\_m (−2 + 2a\_m/(4r² + a\_m)). The constants vanish in the quadratic form, and 1/(4r² + a) = ∫₀^∞ e^{−t(4r²+a)} dt is a mixture of Gaussians. So every term contributes a nonnegative amount. Rescaling the points handles l.

**Walk kernels.** For even k,

  |r−w| + |r+w| = 2|w| + 2(r−|w|)₊

gives −∫|w|k(r−w)dw = −C − ∫(r−|w|)₊ k(w)dw with C = ∫|w|k(w)dw. The constant vanishes in the quadratic form. By Fubini it is enough to treat k(w) = e^{−σw²}, σ > 0. Substituting w = rv and integrating by parts,

  ∫(r−|w|)₊ e^{−σw²}dw = 2r² ∫₀¹ (1−v) e^{−σr²v²}dv = ∫₀¹ (1 − e^{−σr²v²})/(σv²) dv.

So the quadratic form of −∫(r−|w|)₊e^{−σw²}dw is ∫₀¹ Σ u\_i u\_j e^{−σv²r\_ij²}/(σv²) dv ≥ 0. ∎

**The two families.** The Gaussian is a single term. For the Matérn kernel M\_ν(t) = 2^{1−ν}Γ(ν)^{−1}|t|^ν K\_ν(|t|), with K\_ν(x) = ∫₀^∞ e^{−x cosh s} cosh(νs) ds, the substitution y = (x/2)e^s gives

  M\_ν(t) = Γ(ν)^{−1} ∫₀^∞ y^{ν−1} e^{−y} e^{−t²/(4y)} dy,

a mixture of Gaussians, and ∫|w|M\_ν(w)dw = 4ν is finite. ∎

The paper's closed forms (29) and (30) are positive multiples of these convolutions, so they are covered too.

## What is checked

- **Lean** (`lean/ImproperKernels.lean`, Lean 4.36.0 with Mathlib v4.36.0, no `sorry`, standard axioms only): `smoothWalk_cpd`, `gaussianWalk_cpd`, `maternWalk_cpd` (all ν > 0, with K\_ν defined by the integral above), and the general theorem `walk_cpd`, each for every real inner product space. The step from the convolutions to the closed forms (29) and (30) is by hand.
- **Numerics** (`check.py`): random 40-point sets in dimensions 1 to 200 give no negative eigenvalue beyond rounding, while the control −r³ fails clearly.

## Earlier work

No earlier proof of the conjecture was found (searched 29 December 2026): GitHub issues, code and READMEs, indexes of AI-written preprints and results, DataCite, arXiv and a web search. OpenAlex lists no paper on this topic citing this one. Variogram papers such as Porcu and Schilling (arXiv 0812.2936) use the same Bernstein-function method for other kernels. That √u tanh √u is a Bernstein function may well be recorded in the literature on Bernstein functions.
