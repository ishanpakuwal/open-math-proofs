# Conjecture 9 of Hamad and van der Kamp: the period-8 singularity of the third-order DTKQ equation

**AI-assisted proof (Claude)**

## The question

K. Hamad and P. H. van der Kamp, *From integrable equations to Laurent recurrences*, arXiv:1412.5712, J. Difference Equ. Appl. 22 (2016).

The DTKQ equations of Demskoi, Tran, van der Kamp and Quispel are integrable difference equations. The third-order one is

u_{n+3} = α / (u_{n+1} u_{n+2}) − u_n − u_{n+1} − u_{n+2}.

The paper writes u_n = a_n / b_n with polynomials a_n, b_n in the starting values u₁, u₂, u₃ (its Eqs. (82), (83), with b₁ = b₂ = b₃ = 1). Iterating with prime numbers as starting values, the authors observed:

> **Conjecture 9.** The difference of the multiplicities of z₂ in a_n and b_n is periodic: m^a_n(z₂) − m^b_n(z₂) = ζ_{n mod 8}, with ζ = [0, 1, 0, −1, −1, 2, −1, −1].

Here z₂ = u₂. As printed, the last term of Eq. (82) reads a_{n+1} a²_{n+1} b_{n+1} b_n. This must be a misprint for a_{n+1} a²_{n+2} b_{n+1} b_n, which is the term that gives u_n = a_n / b_n. The Lean file uses the corrected term. The paper's Theorem 10, a Laurent recurrence with period-8 coefficients, assumes this conjecture.

## The result

The conjecture is true for every α ≠ 0, over any field of characteristic zero, and for every n. The list ζ is read with n = 1, …, 8 in that order (n = 1 gives 0, n = 2 gives 1, and so on). The computations in `check.py` confirm this reading.

Equivalently, along the hyperplane u₂ = 0 each u_n has a zero or pole of exactly the order ζ_n, and this pattern repeats forever.

## The idea

Start one period with (u_n, u_{n+1}, u_{n+2}) = (x, t·y, z), where t = u₂ and x, y, z have neither a zero nor a pole along u₂ = 0. Write x̄, ȳ, z̄ for their values on that hyperplane.

1. Eight steps of the equation give the orders 0, 1, 0, −1, −1, 2, −1, −1. They then return to the same shape (x′, t·y′, z′) with (x̄′, ȳ′, z̄′) = (−x̄ − 2z̄, ȳ, 2x̄ + 3z̄). This needs only ȳ, z̄, x̄ + 2z̄ ≠ 0. Several orders come from cancellations, so each step is written in a form that shows its exact order. Every identity used is short.
2. The map (x̄, z̄) ↦ (−x̄ − 2z̄, 2x̄ + 3z̄) is linear, unipotent and independent of α. After k periods the values on u₂ = 0 are u₁ − 2k(u₁ + u₃), 1 and u₃ + 2k(u₁ + u₃). None of the conditions ever fails, because each is a nonzero linear form in u₁, u₃ when the characteristic is zero.
3. The difference of multiplicities of u₂ in a_n and b_n is the order of u_n = a_n / b_n along u₂ = 0.

## What Lean checks

`DTKQConjecture9.lean` (Lean 4.36.0, Mathlib v4.36.0, about 440 lines) proves the conjecture as stated, for the paper's own polynomials a_n, b_n. It uses no `sorry` and only Lean's three standard axioms.

| Theorem | Statement |
|---|---|
| `cycle` | one period, over any local domain whose maximal ideal contains t |
| `ord_u` | u_n = u₂^{ζ_n} × (a unit of the local ring at u₂ = 0) |
| `ab_eq` | a_n / b_n = u_n, and a_n, b_n ≠ 0 |
| `conjecture_nine` | multiplicity of u₂ in a_n minus that in b_n = ζ_n |

In the file, indices start at 0, so `X 0, X 1, X 2` are u₁, u₂, u₃. The local ring is the localisation of K[u₁, u₂, u₃] at the prime ideal (u₂).

`check.py` computes the multiplicities directly from Eqs. (82), (83) for n ≤ 10, and the orders of u_n for n ≤ 80 from exact power series in u₂. The output is in `check-output.txt`.

## Not covered

- Fields of positive characteristic. There a condition such as (1 + 2k)u₁ + (2 + 2k)u₃ ≠ 0 can fail for some k.
- The paper's Theorem 10 follows from the conjecture together with the paper's factorisation (84), (85). We did not formalise that step.
- The other members of the DTKQ family, and their degree growth.

## Earlier work

- A. N. W. Hone, T. E. Kouloukas and G. R. W. Quispel, arXiv:1708.09373, prove the Laurent property for a tau-function lift of the DTKQ equations, and derive quadratic degree growth assuming no cancellations. They do not address this conjecture.
- K. Hamad's PhD thesis, *Laurentification* (La Trobe University, 2017), is cited for results on the DTKQ equations for general N. It could not be read here (the La Trobe repository could not be opened), so an overlap cannot be ruled out.

We found no claim of a proof in searches of the web, GitHub (repositories, issues, pull requests), DataCite and Zixuan He's catalogue on 27 December 2026.

## What kind of result this is

This is a mathematical statement from the theory of discrete integrable systems in physics, about the singularity structure of one integrable map. It makes no new claim about nature. It is a modest result: a precise auxiliary conjecture, now settled in full.
