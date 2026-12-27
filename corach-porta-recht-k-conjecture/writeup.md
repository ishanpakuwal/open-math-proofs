# Conde–Moslehian–Seddik Conjecture 2.8 holds only for k = 0

**AI-assisted proof (Claude)**

## The question

C. Conde, M. S. Moslehian and A. Seddik, *Operator inequalities related to the Corach–Porta–Recht inequality*, arXiv:1109.1778 (Linear Algebra Appl., 2012), Section 2, state:

> **Conjecture 2.8.** Let k be a real number such that 0 ≤ k ≤ 2. Then for every natural number n and for every nonzero numbers λ₁, …, λₙ such that |λᵢ/λⱼ + λⱼ/λᵢ + k| ≥ k + 2 for i, j = 1, …, n, the matrix (λᵢλⱼ / (λᵢ² + λⱼ² + kλᵢλⱼ))₁≤ᵢ,ⱼ≤ₙ is positive.

("Positive" means positive semidefinite, as needed for the Schur-product argument in their Remark 2.7.) They use it in Theorem 2.9 to describe the class
D_k(H) = {S invertible : ‖SXS⁻¹ + S⁻¹XS + kX‖ ≥ (k+2)‖X‖ for all X}
as the set of nonzero multiples of self-adjoint invertible S whose spectrum satisfies the same pairwise condition. The wording was checked against the rendered PDF page (page 10). There is only one arXiv version. The journal version (Linear Algebra Appl. 436(9) (2012), 3008–3017) also states it as a conjecture, and its Theorem 2.9 assumes it.

## Result

**Theorem.** For 0 ≤ k ≤ 2, Conjecture 2.8 holds if and only if k = 0.

- **k = 0 (true).** For nonzero reals λᵢ the matrix (λᵢλⱼ/(λᵢ² + λⱼ²)) is positive semidefinite, with no condition needed.
- **0 < k ≤ 2 (false).** Let t = k + 1 + √(k² + 2k), so t + 1/t = 2k + 2 and t > 1, and take λ = (1, −t, −1/t). The condition holds (with equality for the pairs involving 1), but v = (2, 1, 1) gives vᵀAv = 2(c − a) < 0, where a = 1/(k+2) and c = 1/(t² + t⁻² + k).

A rational instance for k = 2 is λ = (6, −36, −1). The matrix is

```
[  1/4     -6/25    -6/25   ]
[ -6/25     1/4     36/1369 ]
[ -6/25    36/1369   1/4    ]
```

and vᵀAv = −25149/68450 for v = (2, 1, 1). The pairwise condition holds: the values of |λᵢ/λⱼ + λⱼ/λᵢ + 2| are 4, 25/6, 25/6 and 1369/36 + 2.

Three numbers are needed: for n = 2 the condition says exactly that the off-diagonal entry is at most the diagonal entry 1/(k+2) in absolute value.

## Proofs

**k = 0.** For a, b ≠ 0, ab/(a² + b²) = ∫₀^∞ (a e^{−a²s})(b e^{−b²s}) ds. So for any real vector x, Σᵢⱼ xᵢxⱼ λᵢλⱼ/(λᵢ² + λⱼ²) = ∫₀^∞ (Σᵢ xᵢλᵢ e^{−λᵢ²s})² ds ≥ 0.

**0 < k ≤ 2.** Here t² + 1 = (2k+2)t. The entries of A = (λᵢλⱼ/(λᵢ² + λⱼ² + kλᵢλⱼ)) are:
- the diagonal entries are 1/(k+2);
- the entry for (1, −t) is −t/(1 + t² − kt) = −t/((k+2)t) = −1/(k+2), and the entry for (1, −1/t) is the same;
- the entry for (−t, −1/t) is 1/(t² + t⁻² + k) = c.

So A = [[a, −a, −a], [−a, a, c], [−a, c, a]], and for v = (2, 1, 1), vᵀAv = 4a + a + a − 8a + 2c = 2(c − a). Since t > 1, t² + t⁻² > 2, so c < a and vᵀAv < 0. The pairwise condition: for (1, −t) the value is −(t + 1/t) + k = −(k+2), and the same holds for (1, −1/t); for (−t, −1/t) it is t² + t⁻² + k > k + 2; the diagonal pairs give exactly k + 2.

## Consequence for Theorem 2.9 (by hand, not in Lean)

Let H be finite-dimensional, k > 0, and S self-adjoint and invertible with eigenvalues λᵢ. In an eigenbasis, SXS⁻¹ + S⁻¹XS + kX = M ∘ X with Mᵢⱼ = λᵢ/λⱼ + λⱼ/λᵢ + k (Schur product). Put C = (1/Mᵢⱼ) when every Mᵢⱼ ≠ 0, which holds under the pairwise condition.
- S ∈ D_k exactly when the Schur multiplier X ↦ (k+2)C ∘ X has norm ≤ 1. Substituting X = C ∘ Y turns one inequality into the other.
- That multiplier is unital, because the diagonal of (k+2)C is 1. A unital linear map on Mₙ with norm ≤ 1 is positive (Paulsen, *Completely Bounded Maps and Operator Algebras*, Chapter 2). A Schur multiplier is positive exactly when its symbol is positive semidefinite. Conversely, a positive map has norm ‖φ(I)‖ = 1.

So **S ∈ D_k ⟺ the matrix (λᵢλⱼ/(λᵢ² + λⱼ² + kλᵢλⱼ)) over the spectrum is positive semidefinite**, which is the matrix of Conjecture 2.8 and is a stronger condition than the pairwise one. With the counterexample above, S = diag(6, −36, −1) satisfies the pairwise condition of Theorem 2.9 for k = 2 but is not in D₂. Numerically, some X has ‖SXS⁻¹ + S⁻¹XS + 2X‖ ≈ 3.354‖X‖ < 4‖X‖ (dk.py). So the set equality in Theorem 2.9 fails for every k in (0, 2] once dim H ≥ 3, and the inclusion in Proposition 2.6(ii) is strict there. Their Remark 2.7 (dim H = 2) is unaffected.

## Lean check

`lean/Conj28.lean` (Lean 4.36.0, Mathlib v4.36.0; about 250 lines; no `sorry`; axioms only propext, Classical.choice, Quot.sound) defines the hypothesis `Cond k λ` (λ nonzero and |λᵢ/λⱼ + λⱼ/λᵢ + k| ≥ k + 2), the matrix `mat k λ`, and `Conj28 k := ∀ n λ, Cond k λ → (mat k λ).PosSemidef` (Mathlib's positive semidefinite). It proves:
- `conj28_false : 0 < k → ¬ Conj28 k` (the 3×3 counterexample with the vector (2, 1, 1));
- `conj28_zero : Conj28 0` (the integral identity, with Mathlib's ∫_{(0,∞)} e^{as} ds = −1/a);
- `conj28_iff : 0 ≤ k → k ≤ 2 → (Conj28 k ↔ k = 0)`.

Checked in Lean: the whole stated claim about Conjecture 2.8. Not in Lean: the consequence for D_k and Theorem 2.9 (the operator-norm argument above).

## Computations

`c28.py` (random search that first found negative eigenvalues), `dk.py` (numerical X for S = diag(6, −36, −1)).

## Earlier claims

None found (2026-12-27): GitHub repository and code search for the arXiv id and the names; the AccelerateHumanity, Kazeshima, LuminaBench and other claim lists; Z. He's catalogue; DataCite (Zenodo); a web search. Seddik's 2020 survey (arXiv:2005.08299) on related characterizations does not mention this conjecture. We also listed the 13 papers that cite this one. None that we could read settles the conjecture; for several we could see only the title or abstract.
