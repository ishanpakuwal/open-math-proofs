# Linear relations for the affine A-type T_z-systems (Hone–Inoue conjecture)

**AI-assisted proof (Claude)**

## The problem

A. N. W. Hone and R. Inoue, *Discrete Painlevé equations from Y-systems*, J. Phys. A 47 (2014)
474007, arXiv:1405.5379, Section 5.1 (Conjecture 5.2; the case N = 4 is their Proposition 5.1). For the affine quiver Ã_{1,N-1} the T_z-system is

    x(n+N) x(n) = Z(n) ( x(n+N-1) x(n+1) + 1 ),      Z(n+N-2) Z(n) = 1,

with N initial values x(0..N-1) and N-2 free coefficients Z(0..N-3). Their **Conjecture**
(after "extensive numerical experiments"; only N = 4 was checked, by computer algebra): for every
N ≥ 3 the iterates satisfy a constant-coefficient linear relation of order 4(N-1)(N-2), with
s = (N-1)(N-2),

    N even:  x(n+4s) - C x(n+2s) + x(n) = 0,
    N odd:   x(n+4s) - A x(n+3s) + B x(n+2s) - A x(n+s) + x(n) = 0,

where A, B, C are first integrals (constant along each orbit).

## Result

Proved for **every N ≥ 3**, completely, in Lean 4 (Mathlib), no `sorry`, standard axioms only:

* `TZ.even_case`, `TZ.odd_case`: for any orbit in any field (values and coefficients never zero);
* `TZGen.hone_inoue_even_cluster`, `TZGen.hone_inoue_odd_cluster`: for the cluster variables
  themselves, as rational functions of x(0..N-1), Z(0..N-3) (a subtraction-free argument shows
  nothing ever vanishes);
* `TZGen.hone_inoue_real`: for every real orbit with positive initial values and coefficients.

In Lean N = q + 2. The coefficients are shown to exist and be independent of n; their being
Laurent polynomials is not claimed. This is a mathematical statement about a discrete
integrable system, not a claim about nature.

## The idea

For the coefficient-free system the classical trick is that the vectors (x(n), x(n+N-1)) have
constant determinant 1 with their successors. With coefficients, the same vectors have
determinant λ(n), where λ(n+1) = λ(n)/Z(n). This gives a three-term relation

    x(n+2) + x(n)/Z(n) = J(n) x(n+1),

and comparing the second coordinates gives a **twisted periodicity**

    J(n+N-1) = Z(n+1) J(n)

(a two-line consequence of the recurrence at n and n+1 and Z(n+N-1) = 1/Z(n+1)). Iterating,
J(n + k(N-1)) = J(n) · ∏_{j<k} Z(n+1+j)^{(-1)^j}.

* N even: after 2s steps the product is 1, so the 2×2 transfer matrices are 2s-periodic with
  determinant product 1, and Cayley–Hamilton for the monodromy gives the 3-term relation.
* N odd: after s steps the product is a constant r or 1/r depending on the parity of n. An
  alternating diagonal gauge turns the shifted transfer matrices into conjugates of the
  original ones; Cayley–Hamilton for the gauged monodromy gives
  x(n+2s) - t x(n+s) + r x(n) = 0 for even n and r x(n+2s) - t x(n+s) + x(n) = 0 for odd n,
  with t and r constant. Multiplying the two quadratics gives the palindromic relation with
  A = t + t/r, B = r + 1/r + t²/r.

## Files

* `lean/HoneInoueTz.lean`: the whole proof (732 lines; Lean 4.36.0, Mathlib v4.36.0).
* `check.py`, `check-output.txt`: independent exact-arithmetic check (Python fractions) for
  N = 3..8: the twisted periodicity, the even-N relation, the two parity relations with the
  constants from the proof, and the odd-N palindromic relation. Output: `ALL CHECKS PASSED`.

## Earlier claims

Searched before the proof work (GitHub repositories, code and issues, the large AI-result
collections, Z. He's catalogue, DataCite including deleted Zenodo records, web search, and papers
citing or near Hone–Inoue: arXiv 2109.11107 (Pallister), 1705.01094, 1711.02063, 2403.00721,
1606.04878 (Galashin–Pylyavskyy)): no proof or claim found. Galashin–Pylyavskyy prove
linearizability for coefficient-free T-systems of type Â⊗A, which does not cover the T_z-system
with coefficients.
