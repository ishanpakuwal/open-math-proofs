# Three-character conformal field theories without Kac-Moody symmetry: the list of candidates is complete

**AI-assisted proof (Claude)**

Source: H. R. Hampapura, S. Mukhi, *Two-dimensional RCFT's without Kac-Moody symmetry*, JHEP 07 (2016) 138, [arXiv:1605.03314](https://arxiv.org/abs/1605.03314).

## The question

Section 3.2 looks for rational conformal field theories with three characters whose characters solve a third-order modular differential equation without extra poles, and which have no Kac-Moody symmetry. The identity character is q^α₀ (1 + m₁ q + m₂ q² + …) with c = −24 α₀. No Kac-Moody symmetry means m₁ = 0, and m₂ must be a non-negative integer. The authors turned this into a search over rational points on an ellipse, tested every m₂ up to 2,000,000, and found nine values, none above 100,000. They write: "We suspect (but cannot rigorously prove) that these are all the solutions."

## The answer

They are all the solutions. For rational exponents with α₀ ≠ 0, the candidates with m₁ = 0 and non-negative integer m₂ are exactly the eleven rows of their Table 1:

| m₂ | α₀ | the other two exponents | c |
|---|---|---|---|
| 1 | 11/60 | −1/60, 1/3 | −22/5 |
| 1 | 17/42 | −1/42, 5/42 | −68/7 |
| 1 | −1/48 | 1/24, 23/48 | 1/2 |
| 2 | 11/30 | −1/30, 1/6 | −44/5 |
| 156 | −1/3 | 2/3, 1/6 | 8 |
| 2296 | −2/3 | 1/3, 5/6 | 16 |
| 49291 | −121/84 | 83/84, 20/21 | 242/7 |
| 63366 | −59/42 | 43/42, 37/42 | 236/7 |
| 63428 | −101/105 | 107/210, 20/21 | 808/35 |
| 90118 | −41/30 | 31/30, 5/6 | 164/5 |
| 96256 | −47/48 | 23/24, 25/48 | 47/2 |

If negative integers are allowed there is exactly one more: m₂ = −164081, with α₀ = −71/60, the others 61/60 and 2/3, and c = 142/5. It repeats a two-character case from the same paper: −164081 and c = 142/5 are the values of the dual of the (2,5) minimal model in Section 3.1.

This is a mathematical statement about the candidate list. Whether a candidate is a real theory is a separate question, which the paper treats with further tests.

## Why it is true

1. Once m₁ = 0 is used, m₂ depends on α₀ alone:
   m₂ = 36 α₀ (−3360 α₀² + 1910 α₀ − 199) / (144 α₀² + 330 α₀ + 187).
2. Write α₀ = u/v in lowest terms. If m₂ is an integer, v divides 36 · 3360 = 120960 = 2⁷ · 3³ · 5 · 7. Looking at the primes 2, 3, 5, 7 one at a time shows that v divides 1680.
3. The other two exponents are rational only if 31 (23 − 36 α₀ − 36 α₀²) is the square of a rational number. In particular it is not negative, so α₀ lies between −1.45 and 0.45.
4. So 1680 α₀ is one of about 3,200 integers. Checking them leaves the list above.

## What the Lean file proves

`ThreeCharacters.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles without `sorry` and uses only the axioms propext, Classical.choice and Quot.sound.

* `table_complete`: a candidate with m₂ ≥ 0 exists for given exponents exactly when they form one of the eleven rows. There is no upper bound on m₂.
* `classification`: the same for all integers m₂, with the one negative row added.
* `candidate_iff`: the step from the differential equation to the algebraic conditions.

A `Candidate` is defined from the paper's recursion, Eq. (3.19), with the Eisenstein series coefficients written out: α₀, α₁, α₂ are the roots of the indicial equation, the series with a₀ = 1, a₁ = 0, a₂ = m₂ solves the equation up to second order, and α₀ ≠ 0. The finite check in step 4 is done inside Lean's kernel.

Taken from the paper: the differential equation itself, and that the exponents of a rational conformal field theory are rational.

`check.py` confirms the list by a different route, through the paper's Eq. (3.31).

## Earlier work

Later papers go much further on the physical classification, with stronger assumptions than integrality of m₂: C. Franc and G. Mason, *Classification of some vertex operator algebras of rank 3* (arXiv:1905.07500), and J. Kaidi, Y.-H. Lin, J. Parra-Martinez, *Holomorphic modular bootstrap revisited* (arXiv:2107.13557). So this result closes a stated gap in the 2016 paper rather than changing what is known about these theories. We found no earlier proof of the completeness of the 2016 list (searched on 27 December 2026: web, arXiv, GitHub, Zenodo records).
