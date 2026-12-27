# Low moments of a conserved symmetric tensor vanish

**AI-assisted proof (Claude)**

## The question

C. Schwartz, *A conjecture about conserved symmetric tensors*, [arXiv:1206.2594](https://arxiv.org/abs/1206.2594) (2012). Let T be a tensor field of rank r on ℝⁿ that is symmetric in all its indices, falls off fast enough at infinity, and is conserved: Σ_i ∂_i T_{i w}(x) = 0 for every string w of r − 1 indices. Consider its moments

M(u; v) = ∫ x_{u₁} ⋯ x_{u_m} T_{v₁ … v_r}(x) dⁿx.

The conjecture says that M(u; v) = 0 whenever m < r, that is, whenever there are fewer coordinates than indices. The paper proves special cases, assuming that the dimension n is large enough, and says of the general case: "I don't see how to prove it." The question came from a study of the gravitational potential of a static source, where these integrals decide whether there is a long-range 1/r term.

## Result

The conjecture is true for every r, every m < r and every dimension n. No lower bound on n is needed.

This is a mathematical statement that comes from physics. It is a small result with a short proof.

## Proof

Write M(U; V) for multisets U (coordinates) and V (indices), which is allowed because T is symmetric. For |U| = m + 1 and |V| = r − 1, integrating x_U · Σ_i ∂_i T_{iV} = 0 by parts gives

(1)  Σ_{j ∈ U} M(U − j; j + V) = 0,

with j counted as often as it occurs in U. The claim is that (1) forces M = 0 when m < r. Use induction on m, for all r > m at once.

**m = 0.** Taking U = {p} in (1) gives M(∅; p + V) = 0, and every index multiset has this form since r ≥ 1.

**Step from m to m + 1.** Suppose |U| = m + 1 and |V| = r, with m + 1 < r. Fix two letters p, q and put

h(U′; V′) = M(p + U′; q + V′) − M(q + U′; p + V′), with |U′| = m and |V′| = r − 1.

Let |B| = m + 1 and |W| = r − 2. Equation (1) for p + B and q + W reads

M(B; p + q + W) + Σ_{j ∈ B} M(p + B − j; q + j + W) = 0.

Exchange p and q and subtract. The first terms are equal and cancel, which leaves Σ_{j ∈ B} h(B − j; j + W) = 0. So h satisfies (1) with m and r − 1, and m < r − 1. By induction h = 0:

(2)  M(p + U′; q + V′) = M(q + U′; p + V′) for all p, q, U′, V′.

Now apply (1) to p + U and V, where |U| = m + 1 and |V| = r − 1. By (2) every one of its m + 2 terms equals M(U; p + V). So (m + 2) M(U; p + V) = 0, and M = 0. ∎

## Remark on the matrices in Section 5 of the paper

For r = m + 1 and all letters different, the paper studies the matrix of system (1), computes its eigenvalues for small k = m, and wants to see that none is zero. That matrix is the adjacency matrix of the odd graph O_{k+1}, whose spectrum is known: (−1)^i (k + 1 − i) with multiplicity C(2k+1, i) − C(2k+1, i−1), for i = 0, …, k. This agrees with the table in the paper, and no eigenvalue is zero. The proof above does not use it, and it is not in the Lean file.

## Lean

`TensorMoments.lean` (Lean 4.36.0, Mathlib v4.36.0) proves the full statement, with no `sorry` and only the standard axioms.

- `core`: equations (1) force M = 0 when m < r.
- `moment_eq_zero`: the conjecture for tensor fields on ℝⁿ. The fall-off condition is that all products of monomials with the components of T, and with their first derivatives, are integrable.
- `moment_eq_zero_of_hasCompactSupport`: the same for continuously differentiable T that vanishes outside a bounded region, with no assumption about integrals.

## Checks

`check.py` confirms by exact ranks that (1) forces all moments to vanish in every tested case with m < r (n ≤ 3, small m and r). It also checks an explicit conserved tensor in the plane: its moments of degree 0 and 1 vanish and a moment of degree 2 does not, so m < r cannot be weakened there.

## Earlier claims

None found in searches of the web, arXiv, GitHub and DataCite (including Zenodo) on 26 and 27 December 2026. The case r = 2, m = 0 or 1 is familiar in physics (for a static stress tensor, ∫ T_ij = 0). The algebra is close to standard facts about representations of sl₂ and about inclusion matrices of subsets, so a specialist may regard the statement as easy.
