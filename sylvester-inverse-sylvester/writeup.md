# Sylvester matrices whose inverse is again a Sylvester matrix, over any field

**AI-assisted proof (Claude)**

## The question

Mariot, Gadouleau, Formenti and Leporati, *Mutually orthogonal latin squares based on cellular automata*, Designs, Codes and Cryptography 88 (2020), arXiv:1906.08249 (v2, Section 6), use the Sylvester matrix of two linear bipermutive cellular automata (LBCA) for a (2,k) secret-sharing scheme. They ask whether the inverse of such a Sylvester matrix can again be of Sylvester type, so that reconstructing the secret is also a cellular-automaton computation. They write:

> "This question has been answered in negative during the Fifth International Students' Olympiad in Cryptography – NSUCRYPTO for LBCA over the finite field F₂. In particular, it has been proved that the only Sylvester matrix over F₂ satisfying this condition is the one defined by the polynomials Xⁿ and 1+Xⁿ, which does not correspond to a pair of LBCA since Xⁿ has null constant term. However, the existence question for Sylvester matrices whose inverses are of Sylvester type remains open for larger finite fields."

The 2025 survey by Mariot and coauthors (arXiv:2503.10320) does not settle the question, and I found no later answer.

## Setting

Let K be any field and n ≥ 1. For polynomials f = f₀ + f₁x + … + fₙxⁿ and g = g₀ + … + gₙxⁿ over K, the Sylvester matrix Syl(f,g) is the 2n × 2n matrix whose first n rows hold the coefficients of f and whose last n rows hold those of g, each row shifted one place to the right of the one above (equation (15) of the paper):

```
row i     (0 ≤ i < n):  f₀ … fₙ starting in column i
row n+i   (0 ≤ i < n):  g₀ … gₙ starting in column i
```

An LBCA of diameter d = n+1 corresponds to a polynomial of degree n with nonzero constant term, so "a pair of LBCA" means f₀, fₙ, g₀, gₙ ≠ 0.

## Result

**Theorem.** Let n ≥ 1 and let f, g ∈ K[x] have degree exactly n. Then Syl(f,g) is invertible with inverse of the form Syl(f′,g′), for some f′, g′ of degree at most n, if and only if

  f = a + b xⁿ, g = c + d xⁿ with ad − bc ≠ 0.

In that case Syl(f,g) = A ⊗ Iₙ with A = [[a,b],[c,d]], and its inverse is Syl(f′,g′) with
f′ = (d − b xⁿ)/(ad − bc) and g′ = (−c + a xⁿ)/(ad − bc).

**Corollary (answer to the question).** A pair of LBCA (f₀, fₙ, g₀, gₙ all nonzero) whose Sylvester matrix has a Sylvester inverse exists over a finite field F_q **if and only if q ≥ 3**. Over F_q there are exactly (q−1)³(q−2) such ordered pairs for every n, and the inverse again comes from a pair of LBCA. For example, over F₃: f = 1 + xⁿ, g = 1 + 2xⁿ, with inverse given by f′ = 2 + 2xⁿ, g′ = 2 + xⁿ.

Over F₂ the conditions force a = b = c = d = 1, so ad − bc = 0. This recovers the F₂ statement quoted above: without the constant-term condition, the only F₂ pairs are (xⁿ, 1+xⁿ) and (1+xⁿ, xⁿ).

## Proof

**Polynomial form.** Write Pₙ for the polynomials of degree < n, identified with row vectors of length n. For row vectors (u,v) ∈ Pₙ × Pₙ, the product (u,v)·Syl(f,g) is the coefficient vector of h = uf + vg ∈ P₂ₙ. Split h = L(h) + xⁿH(h) with L(h), H(h) ∈ Pₙ. Then Syl(f,g)·Syl(f′,g′) = I says exactly:

  (★) for all u, v ∈ Pₙ: L(uf+vg)·f′ + H(uf+vg)·g′ = u + xⁿv.

**"If".** For f = a + bxⁿ and g = c + dxⁿ, row i of the top block has a in column i and b in column n+i. So Syl(f,g) = A ⊗ Iₙ in block form, with inverse A⁻¹ ⊗ Iₙ. That matrix is Syl(f′,g′) for the binomials given above.

**"Only if".** For 0 ≤ k ≤ n−1 write xᵏf = Aₖ + xⁿBₖ with Aₖ = L(xᵏf) and Bₖ = H(xᵏf). Taking u = xᵏ, v = 0 in (★) gives

  (Eₖ) Aₖ f′ + Bₖ g′ = xᵏ.

The coefficient of xⁿ⁻¹ in Aₖ₋₁ is f_{n−k}. Hence x·Aₖ₋₁ = Aₖ + f_{n−k}xⁿ and Bₖ = x·Bₖ₋₁ + f_{n−k}. Subtracting x·(Eₖ₋₁) from (Eₖ) gives, for 1 ≤ k ≤ n−1,

  f_{n−k}·(g′ − xⁿ f′) = 0.

The same computation with u = 0, v = xᵏ (right-hand side x^{n+k}) gives g_{n−k}·(g′ − xⁿ f′) = 0.

Suppose g′ = xⁿf′. Then (E₀), which reads (f − fₙxⁿ)f′ + fₙg′ = 1, becomes f·f′ = 1. This is impossible because deg f = n ≥ 1. So g′ ≠ xⁿf′, and therefore f₁ = … = f_{n−1} = 0 and g₁ = … = g_{n−1} = 0. That is, f = f₀ + fₙxⁿ and g = g₀ + gₙxⁿ. Then Syl(f,g) = A ⊗ Iₙ, which is invertible exactly when det A ≠ 0. ∎

The count in the corollary is the number of matrices [[a,b],[c,d]] over F_q with all four entries nonzero and ad ≠ bc: (q−1)⁴ − (q−1)³.

## Checks

`check.py` loops over every pair (f,g) of degree-n polynomials over F_q, for q ∈ {2,3,5,7} and n ≤ 3 (n ≤ 2 for q = 7). For each pair it inverts Syl(f,g) and tests whether the inverse has Sylvester shape. In every case the pairs found are exactly the binomial pairs with ad − bc ≠ 0. The number with nonzero constant terms is (q−1)³(q−2): 0, 8, 192, 1080. Output is in `check_output.txt`.

## Scope and earlier work

- The NSUCRYPTO 2018 solution (arXiv:1906.04480, problem "Sylvester matrices") treats F₂ and polynomial degrees m, n. For m ≤ n it uses xᵐ and xⁿ + 1, and for m > n it shows that none exist. The case asked about here is m = n over larger fields. I found no treatment of it in the paper's follow-ups, the 2025 survey, the 10m-u open-problems catalog or GitHub.
- The proof works over every field, not only finite ones. It only needs the inverse to have Sylvester shape with polynomials of degree at most n, so f′ and g′ need no nonzero coefficients.
- The proof itself is elementary. No earlier answer to the question was found.

## Lean check

`SylvesterInverse.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound).

* **Checked:** the theorem over every field, for all n ≥ 1 (`SylInv.main`), the explicit inverse (`SylInv.inverse`), the count (q−1)³(q−2) over a finite field with q elements (`SylInv.count`), and that such a pair exists exactly when q ≥ 3 (`SylInv.exists_iff`).
* **Assumed:** nothing. The proof is the one above.
