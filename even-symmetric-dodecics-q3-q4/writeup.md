# Two even symmetric dodecics of Goel, Kuhlmann and Reznick: Q₃ is a sum of squares, Q₄ is not

**AI-assisted proof (Claude)**

## The question

C. Goel, S. Kuhlmann and B. Reznick, *The analogue of Hilbert's 1888 theorem for even symmetric forms*, arXiv:1509.07482 (J. Pure Appl. Algebra 221 (2017), doi 10.1016/j.jpaa.2016.10.003). With power sums M\_k = x₁ᵏ + … + xₙᵏ, set

Q\_n = (M₂³ − 5M₂M₄ + 6M₆)(M₂³ − 7M₂M₄ + 12M₆).

Their Theorem 4.4 shows that Q\_n is positive semidefinite for every n and not a sum of squares for n ≥ 5. Remark 4.5 of the arXiv version (only v1 exists) then says: "We have been unable to determine whether Q₃ and Q₄ are sos."

## Answer

**Theorem.** (a) Q₃ is a sum of squares of real ternary sextic forms. (b) Q₄ is not a sum of squares.

Both parts have exact certificates in rational arithmetic, and [`scripts/check.py`](scripts/check.py) verifies them exactly (sympy). Both parts are also fully proved in Lean 4 with Mathlib (see the Lean section): part (b) is stated for arbitrary real polynomials, not only sextic forms.

Since Q₄ is psd by the paper's Theorem 4.4, part (b) gives another explicit psd quaternary form that is not a sum of squares.

## (a) Q₃ is a sum of squares

[`q3_sos.txt`](q3_sos.txt) lists ten pairs (c\_i, g\_i), where each c\_i is a positive rational and each g\_i is a ternary sextic with rational coefficients, such that Q₃ = Σ c\_i g\_i² exactly.

How it was found. Q₃ is even, so a Gram matrix splits into four blocks, one for each parity class of the degree-6 exponent vectors: sizes 10, 6, 6 and 6. Every square must vanish at the zeros of Q₃, which are the sign versions of (1,1,0) and (1,1,1). At (1,1,1) both factors vanish, so Q₃ vanishes to order 4 there, and every g\_i must also have zero gradient at those points. Restricting to the polynomials that satisfy these linear conditions leaves blocks of sizes 4, 2, 2 and 2. On that face the SDP is strictly feasible: the smallest eigenvalue can be made 0.83. A rounded solution, corrected exactly onto the linear constraints, has every block positive definite (all leading principal minors are positive), and an LDLᵀ factorisation gives the ten squares.

Remark. For n = 3, the first factor is 2R, where R = Σx⁶ − Σx⁴y² + 3x²y²z² is Robinson's form, which is psd but not a sum of squares. So Q₃ multiplies a non-sos form by the sextic 2(3Σx⁶ − 2Σx⁴y² + 3x²y²z²) and the product is a sum of squares. Numerically, the SDP finds no separating functional for that second factor, so it appears to be a sum of squares itself; this point was not certified.

## (b) Q₄ is not a sum of squares

If a form of degree 12 is a sum of squares Σ f\_k², then each f\_k is a form of degree 6. The usual argument: the top-degree parts of the f\_k would otherwise add up to a nonzero sum of squares of degree above 12, and likewise the bottom-degree parts.

Define a linear functional L on quaternary forms of degree 12. Set L(x^a) = 0 if some exponent a\_i is odd. Otherwise L(x^a) = y(sorted a), with these values:

| sorted exponent | y | sorted exponent | y |
|---|---|---|---|
| (0,0,0,12) | 1073 | (0,2,4,6) | 163 |
| (0,0,2,10) | 500 | (0,4,4,4) | 153 |
| (0,0,4,8) | 453 | (2,2,2,6) | 60 |
| (0,0,6,6) | 439 | (2,2,4,4) | 57 |
| (0,2,2,8) | 178 | | |

1. L(Q₄) = −192 < 0.
2. L(p²) > 0 for every nonzero sextic p. Split p by the parity class of its exponent vectors. A product of monomials from two different classes has an odd exponent, so L kills every cross term, and L(p²) = Σ\_c p\_cᵀ M\_c p\_c. There are eight classes, with sizes 20, 10 (six times) and 4. The moment matrix M\_c has (α, β) entry L(x^{α+β}). Each of the eight is positive definite, as all its leading principal minors are positive (exact integer computation).

If Q₄ = Σ f\_k², then L(Q₄) = Σ L(f\_k²) ≥ 0, which contradicts L(Q₄) < 0. ∎

The functional was found by maximising ε subject to L(Q₄) = −1 and M\_c ⪰ εI, with L taken S₄-symmetric (nine unknowns), then rounding and rescaling to integers. The same search without the zero-and-gradient reduction gave max t ≈ −0.025 for the primal, which agrees with this.

## Consequences

Together with the paper's n ≥ 5 result: among n ≥ 3, Q\_n is a sum of squares exactly for n = 3. (For n = 2, Q₂ is a binary form and therefore a sum of squares, but the paper's family starts at n = 3.)

## Lean

[`lean/EvenSymmetricDodecics.lean`](lean/EvenSymmetricDodecics.lean) (Lean 4 + Mathlib; `#print axioms EvenSymDodecic.main` lists only propext, Classical.choice and Quot.sound; no sorry, no native\_decide, no bv\_decide). `Q n` is defined for general n through power sums `M n k = ∑ i, X i ^ k`.

- `Q3_sos : ∃ k (f : Fin k → MvPolynomial (Fin 3) ℝ), Q 3 = ∑ i, f i ^ 2`. Proof: an integer identity 406701648·Q₃ = Σ eᵢ gᵢ² checked by `ring`, then fᵢ = √(eᵢ/406701648)·gᵢ.
- `Q4_not_sos : Q 4 ≠ ∑ i ∈ s, f i ^ 2` for every finite family of arbitrary real polynomials. Proof: (i) `reduce`: if a degree-12 form equals Σ fᵢ², then every fᵢ has total degree ≤ 6 (otherwise the top homogeneous components give Σ hᵢ² = 0, so all hᵢ = 0), and the form equals Σ (degree-6 part of fᵢ)²; (ii) the functional L with the nine values above has L(Q₄) = −192; (iii) for each of the 8 parity blocks, an explicit integer LDLᵀ certificate N\_b·A = Σ w\_k u\_k u\_kᵀ (w\_k > 0) is checked by `decide +kernel`, so L(h²) ≥ 0 for every sextic form h.
- `main` combines both.

## Checks for earlier answers

- The arXiv HTML version still has Remark 4.5 as open.
- OpenAlex lists 19 works citing the paper. All 16 with an arXiv copy were text-searched; none mentions Q₃, Q₄ or the remark.
- Goel's 2014 Konstanz thesis was read through a partly garbled text copy; it does not contain the Q\_n family.
- No GitHub issues match the arXiv id, the authors, or "even symmetric" with sextic or dodecic. No README matches "1509 07482" or "Goel" "Reznick"; the hits are unrelated (checked alvinhhh/solved-conjectures and kolinhuang0427/open-math-results). A code search for the id finds nothing relevant.
- Nothing matches in indexes of AI-written preprints and results, DataCite, or our own repository.
- Journal version: the JPAA text (J. Pure Appl. Algebra 221 (2017)) could be read only through Section 3. Its introduction still lists (3, 2d) for d ≥ 6 and (n, 2d) for n ≥ 4, d ≥ 5 among the undetermined cases, but Section 4, with Theorem 4.4 and the remark, was not readable, so we quote the remark from the arXiv version.
- Not read: "Sums of Squares and Symmetric Polynomials" (2021), the Springer chapter "Positive Polynomials with Special Structure" (2021) and two theses.

## Files

- [`q3_sos.txt`](q3_sos.txt): the exact sum-of-squares decomposition of Q₃.
- [`scripts/check.py`](scripts/check.py): verifies (a) and (b) exactly.
- `scripts/s3.py`, `s4.py`, `ex3.py`, `ldl3.py`: search and rationalisation for (a).
- `scripts/d4.py`, `dx4b.py`: search and rounding for (b).
- `scripts/z.py`: numerical search for zeros.
- `scripts/f2.py`: the second factor for n = 3.
- [`lean/EvenSymmetricDodecics.lean`](lean/EvenSymmetricDodecics.lean): the Lean proof; `scripts/genlean.py` with `scripts/lean_template.lean` regenerates it from the output of `scripts/gen4b.py` and `scripts/lean3gen.py`.
