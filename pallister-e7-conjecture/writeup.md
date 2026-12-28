# Pallister's conjecture for the affine E7 frieze

**AI-assisted proof (Claude)**

## The problem

J. Pallister, *Linear relations and integrability for cluster algebras from affine quivers*,
Glasgow Math. J. (2021), arXiv:1909.10306, section on the affine E7 quiver. The frieze
(bipartite belt) recurrences are

    a(n+1)a(n) = 1 + b(n)          b(n+1)b(n) = 1 + a(n+1)c(n+1)    c(n+1)c(n) = 1 + b(n)d(n)
    d(n+1)d(n) = 1 + c(n+1)e(n+1)f(n+1)    e(n+1)e(n) = 1 + d(n)    f(n+1)f(n) = 1 + d(n)g(n)
    g(n+1)g(n) = 1 + f(n+1)h(n+1)          h(n+1)h(n) = 1 + g(n).

The paper states (Proposition 4.21, proof omitted) that the determinant

    Kt(n) = a(n) h(n+7) - h(n+3) a(n+4)

has period 2, and then states as **Conjecture 4.22**

    Kt(n) = (a(n+12) + a(n)) / h(n+6).

## Result

The conjecture is proved (and the period-2 claim re-proved), completely, in Lean 4 (Mathlib), with no `sorry` and only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* `E7.pallister_conjecture`, `E7.Kt_period2`: for **any** eight sequences in **any** field
  that satisfy the recurrences and never vanish;
* `E7Gen.pallister_cluster`, `E7Gen.period2_cluster`: for the cluster variables themselves, as
  rational functions of the eight initial cluster variables (a subtraction-free argument shows
  no variable is ever zero);
* `E7Gen.pallister_real`: for every real frieze with positive initial values.

This is a mathematical statement about a discrete integrable system, not a claim about nature.

The companion conjecture for the affine E8 quiver is proved in
[pallister-e8-period-two](../pallister-e8-period-two/writeup.md).

## The idea

Write `Kq(n) = a(n)a(n+5) - g(n+2)` (a new closed form for Pallister's period-3 quantity
`K(n) = (a(n+8)+a(n))/a(n+4)`). Take the three vectors

    α = (a(n), h(n+3)),   γ = (a(n+4), h(n+7)),   β = (h(n+6), a(n+9)).

For any three vectors in the plane, det(α,γ)·β = det(β,γ)·α + det(α,β)·γ. The first
coordinate reads

    Kt(n) h(n+6) = det(β,γ) a(n) + det(α,β) a(n+4).

Now det(β,γ) = h(n+6)h(n+7) - a(n+4)a(n+9) = 1 - Kq(n+4) by the h-recurrence and the closed
form, and the product identity det(α,β) = a(n)a(n+9) - h(n+3)h(n+6) = Kq(n)Kq(n+1) - 1 holds.
Using the step-4 linear relation a(n) + a(n+8) = Kq(n) a(n+4) twice and Kq(n+4) = Kq(n+1),
the right side equals a(n) + a(n+12). That is the conjecture, multiplied out.

Ingredients, all proved in the Lean file:

1. step-4 relation `a(n) + a(n+8) = Kq(n) a(n+4)` and `Kq(n+3) = Kq(n)`;
2. the diagram symmetry σ = (a h)(b g)(c f) maps orbits to orbits; σ sends Pallister's
   `J(n) = a(n)h(n+4) - e(n+2)` to `J(n+2)`, so J has period 4; from this,
   `a(n)h(n+4) - a(n+4)h(n)` has period 4, which forces `Kq = σ(Kq) = h(n)h(n+5) - b(n+2)`;
3. the product identity, from the step-4 relation, `Kq = σ(Kq)` and two short row identities.

Period 2 of Kt: the step-4 relation for a and for h gives period 4; the step-6 relations
`a(n) + a(n+6) = J(n) h(n+3)` (and their σ-images) give period 6 (Kt is a Casoratian of two
solutions of the same three-step recurrence); together, period 2.

The local identities (rows of Pallister's kernel matrices, and three facts whose certificates
were found by a computer search over ideal combinations) are generated as Lean lemmas and each
is checked by `linear_combination`; nothing is assumed.

## Files

* `lean/PallisterE7.lean`: the whole proof (1,098 lines; Lean 4.36.0, Mathlib v4.36.0).
* `check.py`, `check-output.txt`: an independent exact-arithmetic check (Python fractions, three
  random positive starts, n from -10 to 23) of the conjecture, the period-2 claim and every
  intermediate identity. Output: `ALL CHECKS PASSED`.

## Earlier claims

Searched before and after the proof (GitHub repositories, code and issues, the large AI-result
collections, Z. He's catalogue, DataCite including deleted Zenodo records, web search, Pallister's
later papers): no earlier proof or claim of the conjecture found.

Pallister's 2020 Kent PhD thesis ("Linearisability and Integrability of Discrete Dynamical Systems
from Cluster and LP Algebras", https://kar.kent.ac.uk/81841) was read here through an automated
text extract (not every page checked by eye). In it, the period-2 property of Kt is proved
(Section 2.5.3, Proposition 2.30: period 4, and period 6 via the symmetry, hence period 2), so our
period-2 theorem is **not new**; it is included because the Lean proof needs no outside input.
The formula Kt(n) = (a(n+12)+a(n))/h(n+6) is still stated there as **Conjecture 2.31**.
