# Up steps at heights mod m on Dyck paths: proof of Eu–Fu Conjecture 5.2, and its general form

**AI-assisted proof (Claude)**

**Status: proved.** Both parts of the conjecture hold. They are the cases k = 1 and k = 2 of a closed formula for G^{(m−1−k;m)} − G^{(k;m)}, valid for every k.

## The conjecture

S.-P. Eu and T.-S. Fu, *Exterior pairs and up step statistics on Dyck paths*, Electron. J. Combin. 18 (2011) #P92 (arXiv:1010.5673). An up step that rises from y = h − 1 to y = h is *at height h*. For 0 ≤ c ≤ m − 1, let

G^{(c;m)}(x, y) = Σ_n Σ_{P ∈ C_n} x^n y^{#up steps of P at a height h ≡ c (mod m)}.

The authors prove (Theorem 1.2) that G^{(m−1;m)} − y G^{(0;m)} = (1 − y) U_{m−2}(1/(2√x)) / (√x U_{m−1}(1/(2√x))), where U_n is the Chebyshev polynomial of the second kind. They then state, from computer evidence, and ask for an algebraic or combinatorial proof:

> **Conjecture 5.2.** (i) For m ≥ 4, G^{(m−2,m)} − G^{(1,m)} = (1 − t) U_{m−4}(1/(2√x)) / [U_{m−2}(1/(2√x)) − y√x U_{m−3}(1/(2√x))].
> (ii) For m ≥ 6, G^{(m−3,m)} − G^{(2,m)} = (1 − t) U_{m−6}(1/(2√x)) / [U_{m−2}(1/(2√x)) − y U_{m−4}(1/(2√x)) + √x U_{m−5}(1/(2√x))].

The variable t appears nowhere else in the paper. It must be y: the printed formulas are false for t ≠ y and true for t = y. We checked the arXiv text and the rendered PDF page; the EJC version states the same conjecture.

## Notation

Let u_n = u_n(x) = Σ_{j≥0} (−1)^j C(n−j, j) x^j, so that u_0 = u_1 = 1, u_{−1} = 0 and u_{n+1} = u_n − x u_{n−1}. Then x^{n/2} U_n(1/(2√x)) = u_n(x). In this notation the conjecture reads

(i) G^{(m−2;m)} − G^{(1;m)} = (1 − y) x u_{m−4} / (u_{m−2} − y x u_{m−3}),
(ii) G^{(m−3;m)} − G^{(2;m)} = (1 − y) x² u_{m−6} / (u_{m−2} − y x u_{m−4} + x² u_{m−5}).

## Theorem

For m ≥ 3 and 1 ≤ k ≤ m − 2,

G^{(m−1−k;m)} − G^{(k;m)} = (1 − y) x · δ_k / (u_{m−1} + (1 − y) x u_{k−1} u_{m−k−2}),  where δ_k = u_{k−1} u_{m−k−3} − u_{k−2} u_{m−k−2}.

When m ≥ 2k + 1, δ_k = x^{k−1} u_{m−2k−2}. For k > m − 1 − k, swap the roles of k and m − 1 − k.

For k = 1 the denominator is u_{m−1} + (1−y) x u_{m−3} = u_{m−2} − y x u_{m−3}. For k = 2 it is u_{m−1} + (1−y) x u_{m−4} = u_{m−2} + x² u_{m−5} − y x u_{m−4}. So k = 1 and k = 2 give exactly (i) and (ii).

## Proof

**Continued fraction and transfer matrix.** Let w_h = y if h ≡ c (mod m) and w_h = 1 otherwise. Splitting a Dyck path at its returns to each level gives the continued fraction G^{(c;m)} = T_1, where T_h = 1/(1 − w_h x T_{h+1}), and T_{h+m} = T_h by periodicity. The map T ↦ 1/(1 − w x T) is the Möbius map of the matrix [[0, 1], [−wx, 1]]. Put K = [[0, 1], [−x, 1]] and Y = [[0, 1], [−yx, 1]] = K + ε e₂e₁ᵀ, where ε = (1 − y)x. Writing the residue c as a level c ∈ {1, …, m} in the first period, T_1 is a fixed point of

M = K^{c−1} Y K^{m−c} = K^m + ε v wᵀ,  where v = K^{c−1}e₂ = (u_{c−2}, u_{c−1})ᵀ and wᵀ = e₁ᵀK^{m−c} = (−x u_{m−c−2}, u_{m−c−1}).

Here we used K^n = [[−x u_{n−2}, u_{n−1}], [−x u_{n−1}, u_n]], which follows by induction from the recurrence. A fixed point T of M = [[α, β], [γ, δ]] satisfies γT² + (δ − α)T − β = 0. Write a = c − 1 and b = m − c − 2, and P = u_{m−1}, and use u_m + x u_{m−2} = u_{m−1}. Then G^{(c;m)} satisfies A T² + B T + C = 0, where

A = −x(P + ε u_a u_b),  B = P + ε(u_a u_{b+1} + x u_{a−1} u_b),  C = −(P + ε u_{a−1} u_{b+1}).

G^{(c;m)} is the only root that is a formal power series with constant term 1. The product of the roots is C/A, whose expansion begins with 1/x, so the other root is not a power series.

**The two levels k and m − 1 − k.** Level c = k gives (a, b) = (k − 1, m − k − 2). Level c′ = m − 1 − k gives the same pair with a and b swapped. So A is the same for both. Let B, C and B′, C′ be the other coefficients, and let δ′ = u_a u_{b−1} − u_{a−1} u_b. Using u_{n+1} + x u_{n−1} = u_n repeatedly:

- B′ − B = 2εx δ′ and C′ − C = −εδ′;
- B + B′ = 2(P + ε u_a u_b) = −2A/x.

Let T = G^{(k;m)} and D = εδ′/(P + ε u_a u_b) = −εx δ′/A. Then

A(T + D)² + B′(T + D) + C′ − (AT² + BT + C) = D(2AT + AD + B′) + (B′ − B)T + (C′ − C).

Here AD = −εxδ′ and B′ = (B + B′)/2 + εxδ′ = P + εu_a u_b + εxδ′, so AD + B′ = P + ε u_a u_b. Hence D(AD + B′) = εδ′, and D·2AT = −2εxδ′T. The right-hand side is therefore −2εxδ′T + εδ′ + 2εxδ′T − εδ′ = 0. So T + D is a root of the quadratic for level m − 1 − k. It is a power series with constant term 1, because the denominator P + εu_a u_b has constant term 1. Hence G^{(m−1−k;m)} = G^{(k;m)} + D, which is the theorem with δ_k = δ′.

**Closed form of δ′.** Let Δ(a, b) = u_a u_{b−1} − u_{a−1} u_b. Then Δ(0, b) = u_{b−1}, and Δ(a+1, b+1) = x Δ(a, b) by the recurrence. So Δ(a, b) = x^a u_{b−a−1} for b ≥ a − 1. With a = k − 1 and b = m − k − 2 this gives δ′ = x^{k−1} u_{m−2k−2}. ∎

## Checks

`check.py` computes G^{(c;m)} as truncated power series (to x^{21}) from the continued fraction, for y = 3, −2/7 and 5/3. It confirms the printed formulas (i) and (ii), with t = y, for 4 ≤ m ≤ 9, and shows that the reading "G^{(m−2)} − y·G^{(1)}" is false. It also confirms the general theorem and the closed form of δ′ for all 3 ≤ m ≤ 12 and 1 ≤ k ≤ m − 2 (output in check_output.txt).

## Earlier claims

Searched on 2026-12-27: the web, GitHub code search, the 10m-u open-problems catalog and the kolinhuang0427 results list. No proof or other claim was found. The EJC version (2011) still states Conjecture 5.2 as open.

## Lean check

File: `EuFu.lean` (Lean 4.36.0, Mathlib v4.36.0, 565 lines). It compiles with no `sorry`, and `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`. It uses no `native_decide`.

**Checked in Lean, nothing assumed:**
- Definition of G^{(c;m)}, by counting Dyck paths. G^{(c;m)} is a power series in x over ℤ[y]. The coefficient of xⁿ is the sum of y^(number of up steps at a height ≡ c mod m), taken over the step sequences of length 2n that never go below 0 and end at 0.
- `T_rec`: the first-return recurrence T_h = 1 + w_{h+1} x T_{h+1} T_h, where T_h counts paths started at height h. It is proved from the definition by splitting each path at its first return (`decomp`, `decomp_unique`).
- `T_period`: T_{h+m} = T_h.
- `quad`: the quadratic for each level, obtained by composing the recurrence over one period. This uses the transfer matrix K^{c−1} Y K^{m−c} and the formula for Kⁿ (`K_pow`). It replaces the continued fraction.
- `quad_unique`: a quadratic A T² + B T + C with A(0) = 0 and B(0) a unit has only one power-series root. This replaces the choice of root.
- `general`: the theorem for all m ≥ 3 and 1 ≤ k ≤ m − 2, in the form (G^{(m−1−k;m)} − G^{(k;m)}) · (u_{m−1} + (1−y) x u_{k−1} u_{m−k−2}) = (1−y) x δ_k. The second factor is proved to be a unit, so this is the stated quotient.
- `delta_closed`: δ_k = x^{k−1} u_{m−2k−2} for m ≥ 2k + 1.
- `conj_5_2_i` and `conj_5_2_ii`: parts (i) and (ii), read with t = y, in the u_n form given under Notation above, each with its denominator proved to be a unit.
- `cheb_u`: x^{n/2} U_n(1/(2√x)) = u_n(x) for real x > 0, using Mathlib's Chebyshev polynomials U. This links the u_n form to the printed Chebyshev form: multiply the numerator and the denominator by x^{(m−2)/2}.

**Assumed:** nothing.

**By hand only:** the reading t = y of the printed formulas (explained above). The numerical checks are not part of the theorem.
