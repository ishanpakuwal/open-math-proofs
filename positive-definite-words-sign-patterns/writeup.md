# Words in two positive definite 2×2 matrices: signs of the exponents are not enough

**AI-assisted proof (Claude)**

## The question

For positive definite matrices A, B and nonzero real numbers αⱼ, βⱼ, consider the generalized word

W(A, B) = A^α₁ B^β₁ A^α₂ B^β₂ ⋯ A^α_N B^β_N.

C. Hillar, C. R. Johnson and I. M. Spitkovsky, *Positive eigenvalues and two-letter generalized words* (Electron. J. Linear Algebra 9 (2002), 21–26; arXiv math/0504573), call the sequence α₁, β₁, …, α_N, β_N **2-good** if W(A, B) has only positive eigenvalues for all positive definite 2×2 matrices A, B. For N = 2 they show that this depends only on the signs of the exponents, and they write that they do not know whether this is true for sequences of arbitrary length.

## Results

**Theorem 1 (answer to the question: no).** The sizes of the exponents matter, already for N = 3. The word

A B⁻¹ A B A⁻¹ B

has only positive eigenvalues for all positive definite A, B of every size n. The word

A B⁻³ A B A⁻² B²

has the same signs, but for A = diag(4, 3) and B = [[5, 1], [1, 5]] it has determinant 1 and trace 497575/248832 < 2, so its eigenvalues are not real.

**Theorem 2 (which sign patterns are always good).** Every sequence with a given sign pattern is 2-good if and only if all the α's have the same sign or all the β's have the same sign.

"If" is Theorem 3 of the paper. "Only if" is new: when both sequences have mixed signs, some sizes make the word bad.

**Theorem 3 (which sign patterns are never good).** Let the *winding number* of the sequence be ω = Σⱼ sgn(βⱼ)(sgn(αⱼ₊₁) − sgn(αⱼ)), with α_{N+1} = α₁. If ω ≠ 0, the sequence is not 2-good, whatever the sizes are. In the paper's terms: a sequence of reduced class m ≥ 2 is never 2-good.

Theorem 6 of the paper proves this for m ≡ 2 or 3 mod 4. In an irreducible sequence of class m ≥ 2 the signs alternate around the cycle, so m is even, and that theorem covers exactly the classes m ≡ 2 mod 4. What Theorem 3 adds is the classes divisible by 4.

So the signs settle the question except when the reduced class is 1 and both sequences have mixed signs. In that case bad sizes always exist (Theorem 2), and for the pattern in Theorem 1 good sizes exist too. We do not show that good sizes exist for every such pattern.

All three theorems are proved in Lean 4 with Mathlib in `lean/PDWords/Main.lean`: `GW.signs_do_not_decide`, `GW.pattern_good_iff`, `GW.not_good_of_winding` and `GW.not_good_of_reduced`. The definitions are for complex positive definite matrices and arbitrary real powers. The only axioms used are propext, Classical.choice and Quot.sound. In Lean the bad word of Theorem 1 comes from Theorem 2. The numerical example above was checked separately in exact arithmetic.

## Proofs

**The good word in Theorem 1.** A B⁻¹ A B A⁻¹ B = (A B⁻¹ A)(B A⁻¹ B). Both factors are positive definite, and a product of two positive definite matrices has positive eigenvalues.

**Turning angles.** Take

A = diag(eˣ, e⁻ˣ) and B = [[cosh x, sinh x], [sinh x, cosh x]].

Then A^a and B^b are the same matrices with xa and xb in place of x. If P is positive definite, then v and Pv make an angle less than π/2, so the angle by which P turns v is well defined and continuous. Adding these angles over all factors of the word, from right to left, gives a total turning angle Θₓ(v) that is continuous in x, with Θ₀(v) = 0.

*Key remark.* If |Θ_X(v)| > π for some X and v, the word is bad. By the intermediate value theorem Θₓ(v) = ±π for some x, and then Wv is a negative multiple of v, so W has a negative eigenvalue.

**Theorem 3.** For large x the matrix A^a pushes every direction, except one, close to angle 0 if a > 0 and close to π/2 if a < 0 (modulo π). In the same way B^b pushes to π/4 if b > 0 and to 3π/4 if b < 0. So if we start in the direction of A^α₁, then as x → ∞ each factor turns the vector by π/4 in one direction or the other. Between B^β and the neighbouring powers of A the direction is given by the product of the signs. Over the whole word these turns add up to ωπ/4, and the vector returns to the direction of A^α₁, so 4 divides ω. If ω ≠ 0, the turn is at least π in absolute value. Starting at angle π/8 from the direction of A^α₁, on the suitable side, makes the limit at least 9π/8. So |Θₓ(v)| > π for large x, and the word is bad by the key remark.

The number ω does not change under the paper's cancellation rule. For an irreducible sequence of class m ≥ 2 the signs of the α's alternate and so do the signs of the β's, so |ω| = 2m ≠ 0.

**Theorem 2, "only if".** Suppose both sequences have mixed signs. Let α_k be the first α whose sign differs from that of α₁. Then some β before α_k and some β after it have opposite signs, since otherwise all β's would have the same sign. So the word contains, in this order, factors A^α₁, B^β, A^α_k, B^β′ with sgn α_k = −sgn α₁ and sgn β′ = −sgn β. These four alone form a word with ω = ±4, so |Θ_X(v)| > π for some X and v. Now give all other exponents the size η > 0 with their own signs. At η = 0 these factors are the identity, and Θ_X(v) is continuous in η, so |Θ_X(v)| > π still holds for small η > 0. The word is bad by the key remark. ∎

## Related work

- Hillar and Johnson (arXiv math/0504587; Fields Inst. Commun. 37 (2003)) study which generalized words have positive eigenvalues for matrices of *every* size, and note that a product of two symmetric (palindromic) words does. The good word in Theorem 1 is of this kind.
- F. Garbe and F. Wei (arXiv 2605.02314, 2026) characterize the ordinary words that are good for every size n. Leo Gao (GitHub, Leo66Gao/solved-conjectures, no. 16, November 2026) claims the same for arbitrary real exponents. These results use matrices of large size to show that a word is bad, and do not decide the case n = 2.
- I. M. Spitkovsky, *On polynomials in two projections* (Electron. J. Linear Algebra 15 (2006), 154–158), cites the source but does not treat the question.
- We searched GitHub, Zenodo records and the web on 28 December 2026 and found no earlier answer. We also checked the papers that OpenAlex lists as citing the source, except C. Hillar's doctoral thesis, *Solving Polynomial Systems With Special Structure*, of which we found no copy.
