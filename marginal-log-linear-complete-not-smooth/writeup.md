# A complete marginal log-linear parameterization that is not smooth

**AI-assisted proof (Claude)**

**Source.** R. J. Evans, "Smoothness of marginal log-linear parameterizations", *Electronic Journal of Statistics* 9 (2015) 475–491, [arXiv:1406.6766](https://arxiv.org/abs/1406.6766) (v2), Section 7:

> Conjecture. Any complete MLL parameterization is smooth.

There, a collection P of effect–margin pairs (L, M), ∅ ≠ L ⊆ M ⊆ V, is *complete* if every non-empty L ⊆ V occurs as an effect exactly once. λ\_L^M = 2^{-|M|} Σ\_{x\_M} (−1)^{|x\_L|} log p\_M(x\_M). λ\_P is a *smooth parameterization* if it is a homeomorphism of the open simplex onto an open set, twice continuously differentiable, **and its Jacobian has full rank everywhere**. Evans showed 63 of the 104 complete parameterizations on three binary variables are smooth and left at most 36 open.

**Result.** The conjecture is false, already for three binary variables. We found no earlier counterexample (two sources could not be read; see the end). The complete, non-hierarchical parameterization

| margin | effects |
|---|---|
| 1 | 1 |
| 12 | 12 |
| 13 | 13 |
| 23 | 2, 23 |
| 123 | 3, 123 |

i.e. λ\_P = (λ\_1^{1}, λ\_2^{23}, λ\_3^{123}, λ\_{12}^{12}, λ\_{13}^{13}, λ\_{23}^{23}, λ\_{123}^{123}), has a Jacobian that is singular at some strictly positive distribution. So it is not a smooth parameterization.

## Proof

Write p(x) ∝ q(x) for x ∈ {0,1}^3, with q(111) = 1 and q = (q\_000, …, q\_110) ∈ (0,∞)^7 free (cells ordered by 4x\_1 + 2x\_2 + x\_3). Every λ\_L^M with L ≠ ∅ is invariant under scaling q (the signs (−1)^{|x\_L|} sum to 0 over x\_M), so q ↦ p is a diffeomorphism of (0,∞)^7 onto the open simplex, and λ\_P has full-rank Jacobian at p iff the 7×7 matrix J(q) = ∂λ\_P/∂q does. Its entries are rational:

∂λ\_L^M/∂q\_y = 2^{-|M|} (−1)^{|y\_L|} / q\_M(y\_M),  q\_M(y\_M) = Σ\_{x: x\_M = y\_M} q(x).

So det J(q) is a rational function of q, continuous on the connected set (0,∞)^7. Exact rational arithmetic (sympy; independently re-derived by 40-digit finite differences, `scripts/fd.py`) gives

* at q ≡ 1 (the uniform distribution): det J = 1/4096 > 0;
* at q = (q\_000, q\_001, q\_010, q\_011, q\_100, q\_101, q\_110, q\_111) = (1/20, 5, 1, 1/20, 1/10, 1/2, 10, 1): det J = −1311357142775 / 6327089473748736 < 0.

By the intermediate value theorem det J vanishes at some point of the segment between them, a strictly positive distribution at which the Jacobian of λ\_P has rank < 7. ∎

## Theorem 2: not even injective (computer-certified, not in Lean)
The sign change is a fold. Let q′ = (50699/967294, 2135111/429373, 753630/766441, 10657/216206, 47644/465237, 111331/216798, 9040669/914380, 1) (unnormalised, rational). There is a q with |q − q*| ≤ 10⁻¹⁵ in every coordinate, where q* = (0.051887310454664379684, 5.0195460060939230547, 1.0269745428314685424, 0.05518243811585973336, 0.10632565287144689064, 0.49740654433172972177, 10.081665937682915514, 1), such that λ\_P(q) = λ\_P(q′). The two points differ by 0.19 in the seventh coordinate, so they are different distributions with all seven parameters equal. Certificate: Krawczyk test in outward-rounded interval arithmetic (mpmath.iv, 40 digits) on the box of radius 10⁻¹⁵, with F(q′) enclosed by interval evaluation at the exact rationals (`scripts/kraw.py`, found by `scripts/fold.py` along the kernel direction at the singular point t ≈ 0.99773 of the segment). So λ\_P is not a homeomorphism onto its image either: the parameterization fails twice over.

## Place in the paper's count
Up to relabelling the variables there are 104 complete parameterizations on three binary variables; our enumeration of the 512 assignments L ↦ M(L) reproduces that number. The paper proves 63 of them smooth and leaves 41, among which it finds smooth maps between a group of four and a group of three, so at most 36 cases stay open. The paper does not list the 41, so we cannot name their table positions. The two classes found here have to be among the 41, because they are not smooth. If either lies in the group of four or the group of three, the whole group is non-smooth. At least 2 of the open cases are therefore settled, both negatively; the other open cases show no sign change of det J in our scan and stay open.

## Further computation
* All 512 complete assignments L ↦ M(L) on three binary variables were scanned (`scripts/j.py`, 300 random Dirichlet points each, exact sign re-check for the witness). Sign changes of det J occur in exactly two classes up to relabelling the variables (12 of the 512 assignments, six in each class): the one above, and the same with effect 23 moved from margin 23 to margin 123. Both are non-hierarchical. A second scan with 3,000 points per assignment found the same 12 and no others. A parameterization with no sign change found is not thereby shown smooth.
* Neither of the two classes is among the parameterizations the paper shows to be smooth (checked against every table in the paper).

## Lean
`lean/CompleteNotSmooth.lean` (352 lines, Lean 4.36 + Mathlib, standard axioms only) proves `MLL.main`: there is a strictly positive p on {0,1}^3 with Σp = 1 and a non-zero v with Σv = 0 such that each of the seven parameters λ\_L^M(p + t v) has derivative 0 at t = 0, i.e. the Jacobian on the open simplex has rank < 7. `MLL.complete` checks that the seven pairs form a complete parameterization. The derivative formula (`hasDerivAt_lam`), the two exact determinants (via LU factorisations checked by kernel computation over ℚ), the intermediate value step and the passage from a singular matrix to a tangent direction are all in the file. λ\_L^M is defined there as (1/8) Σ\_{x ∈ {0,1}^3} (−1)^{|x\_L|} log p\_M(x\_M), which equals the paper's 2^{-|M|} Σ\_{x\_M} because each margin cell has 2^{3−|M|} extensions.

## What this does and does not say
It disproves the conjecture as stated (Jacobian full rank is part of the definition). It does not decide whether the paper's motivating conditional-independence models are curved exponential families by other parameterizations.

## Earlier claims
Our own results: nothing. GitHub issue, README and code searches ("marginal log-linear" with smooth / complete / Evans; arXiv id): nothing beyond bibliographies and Evans's publication list (which lists no later paper on this). OpenAlex citers of the EJS paper (11) and title search "marginal log-linear": read Ghosh–Vellaisamy arXiv 1711.00680, Rudas–Bergsma arXiv 2304.03380, Forcina arXiv 2204.08538, Evans–Didelez arXiv 2109.03694, Evans arXiv 1801.08364: none states a non-smooth complete parameterization; Rudas–Bergsma repeat that two parameters with the same effect cannot both occur. DataCite "marginal log-linear" (since 2015): nothing. **Unread:** the 2024 Springer chapter "Smoothness of Marginal Log-Linear Parameterizations" (T. Rudas, doi 10.1007/978-3-031-55855-9\_9), which we could not open, and Evans's slides on stats.ox.ac.uk, which we could not open either; Zenodo 24831088 (A. Henriksson, 2026, "Complete and partial specifications of multi-way tables by odds ratios", a citer, no abstract or file list available).
