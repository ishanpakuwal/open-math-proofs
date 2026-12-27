# Degree growth of the lattice KdV reductions: van der Kamp's conjectures

**AI-assisted proof (Claude)**

## The question

P. H. van der Kamp, *Growth of degrees of integrable mappings*, arXiv:1005.2065, J. Difference Equ. Appl. 18 (2012) 447–460.

Periodic reductions of the lattice potential KdV equation, a standard model in the theory of discrete integrable systems, give the mapping

x_n = x_{n−q} − α / (x_{n−s₁} − x_{n−s₂}),  q = s₁ + s₂,

with s₁ > s₂ coprime. Each x_n is a fraction of two polynomials in the q starting values. For a typical mapping the degrees grow exponentially. Slow growth is a widely used sign of integrability. The paper proves upper bounds in the cases it could check by computer, and conjectures:

- **Conjecture 1.** The square of w_n = a_{n−s₁}b_{n−s₂} − a_{n−s₂}b_{n−s₁} divides both a_{n+q} and b_{n+q}, the unreduced numerator and denominator.
- **Conjecture 2.** Along the projective mapping, the multiplicity of a new common factor doubles at most steps, and after q steps is suddenly one higher than double.
- **Growth.** For all coprime s₁, s₂ the degree of x_n grows like n² / (2 s₁ s₂), except when s₁ + s₂ = 4.
- **Projective growth.** The degree of the n-th iterate in projective space grows like (s₁ + s₂) n² / (2 s₁ s₂).

## The result

All four are true, for every coprime pair s₁ > s₂ ≥ 1 other than (3,1), over any field and for any α ≠ 0. The degrees are exact, not only upper bounds:

- in lowest terms, x_n has denominator of degree d_n and numerator of degree d_n + 1, where d_n = d_{n−s₁} + d_{n−s₂} − d_{n−q} + 1, starting from q zeros;
- the n-th projective iterate has degree exactly 1 + d_n + d_{n+1} + … + d_{n+q−1}.

The pair (3,1) is the paper's own exception. There the growth is linear, and the paper solves that mapping explicitly. Our theorems do not cover it.

## The idea

1. Write x_n = P_n / C_n, where C_n C_{n−q} = P_{n−s₁} C_{n−s₂} − P_{n−s₂} C_{n−s₁} and P_n C_{n−q} = P_{n−q} C_n − α C_{n−s₁} C_{n−s₂}. An algebraic identity shows that both divisions are exact when the earlier C's are different primes, so P_n and C_n are polynomials.
2. The terms of highest degree never cancel. This gives the exact degrees of P_n and C_n.
3. What could still go wrong is a hidden common factor. Moving one step in time is an isomorphism between rings of fractions, so it carries primes to primes. This reduces the question to one polynomial, the first denominator, and its behaviour in the first few steps.
4. That polynomial does not divide a later denominator. Near the time q steps after it appears, this is a leading-term comparison, which fails only for (3,1). Later, it is a counting argument: if the same singularity came back, q independent starting values would depend on fewer than q quantities.
5. So all C_n with n ≥ q are primes, no two of them equal up to a constant, and none divides its P_n. The four statements follow by counting prime factors and solving the recurrence for d_n.

## What Lean checks

`KdVGrowth.lean` (Lean 4.36.0, Mathlib v4.36.0) proves all of the above. It uses no `sorry` and only Lean's three standard axioms. In the file a = s₁, b = s₂, and indices start at 0, where the paper starts at 1.

| Theorem | Statement |
|---|---|
| `orbit_defined` | no division by zero along the generic orbit |
| `reduced_degree` | exact degrees of x_n in lowest terms |
| `conjecture_one` | Conjecture 1 |
| `growth` | deg x_n / n² → 1/(2 s₁ s₂) |
| `projective_degree`, `projective_growth` | exact projective degree and its growth |
| `conjecture_two`, `conjecture_two_coords` | Conjecture 2 |
| `C_prime`, `C_rel` | the reduced denominators are pairwise different primes |

**Reading of Conjecture 2.** The paper words it informally. We used the sequence that the paper defines right after it: t₁ = 1, then t_{k+1} = 2t_k − 1 for k = s₁, s₂, t_{k+1} = 2t_k + 1 for k = q, and t_{k+1} = 2t_k otherwise. We prove that this is exactly the multiplicity of each new prime factor in the last coordinate. The last starting coordinate is set to 1. In the other coordinates the multiplicity is at least as large, except for the coordinate holding that denominator, where it is one less.

`check.py` compares the statements with direct computation for small cases. Its output is in `check-output.txt`. It also shows that the degree formula and the multiplicities do fail for (3,1).

## Not covered

- The pair (3,1), and pairs with a common factor.
- Other lattice equations, which the paper's conclusion suggests as further work.

## Earlier work

- J. A. G. Roberts and D. T. Tran, *Algebraic entropy of (integrable) lattice equations and their reductions*, arXiv:1703.01069, derive quadratic growth for such reductions subject to an "enabling conjecture" about common factors.
- A. Dzhamay, A. Stokes and R. Willox, arXiv:2612.09364 (December 2026), prove quadratic growth by algebraic geometry for the (1,s) reductions of the related discrete KdV equation, and describe the general case as still conditional.
- T. Mase, arXiv:1505.01722, proves the Laurent property and zero entropy for reductions of the related bilinear equations, and arXiv:2402.16206 computes exact degrees for lattice equations without periodic reduction. M. Kanki, J. Mada, T. Mase and T. Tokihiro introduced coprimeness of the iterates as an integrability test (for example arXiv:1311.0060), so using irreducibility and coprimeness is not new.
- K. Hamad and P. H. van der Kamp, arXiv:1412.5712, study related bilinear recurrences. Hamad's master's thesis (La Trobe, 2013), *Proving polynomial growth of degrees*, could not be read here (the La Trobe repository could not be opened). The only paper we found that cites it, Hamad and van der Kamp arXiv:1412.5712, cites it for the degree growth of a different family, the DTKQ equations, and for a factorisation of those iterates. Roberts and Tran (2017) still treat the general reductions as conditional. Some overlap with the thesis cannot be ruled out.

We found no earlier full proof of the four statements in searches of arXiv, the web, GitHub and DataCite on 27 December 2026.

## What kind of result this is

It is a mathematical statement from the theory of integrable systems in physics. It is not a new claim about nature.
