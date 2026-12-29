# A zero entry in the critical vector at the supremal p-negative type (Sánchez, Conjecture 6.3.2)

**AI-assisted proof (Claude)**

**Lean status:** complete. The supremal p-negative type, the matrix and the conclusion are all in Lean.

## The conjecture

S. Sánchez, *The p-negative type behaviour of finite metric spaces*, PhD thesis, UNSW Sydney, 2014
(doi 10.26190/unsworks/16886), Section 6.3. For a finite metric space (X, d), A\_p is the matrix
(d(x\_i, x\_j)^p), and ℘(X, d) is the supremal p-negative type. His Corollary 3.2.2 says that if ℘ < ∞,
then det A\_℘ = 0 or ⟨A\_℘⁻¹1, 1⟩ = 0. He observed numerically that in the second case the critical vector
A\_℘⁻¹1 never seems to have a zero entry, and conjectured:

> **Conjecture 6.3.2.** If (X, d) is a finite metric space with ℘(X, d) < ∞ and ⟨A\_℘⁻¹1, 1⟩ = 0, then
> α = A\_℘⁻¹1 does not contain any zero entries.

His motivation: then every point would take part in the critical simplex, and removing any point would
strictly raise ℘.

## The counterexample

Let X be the 7-vertex graph with edges 04, 05, 14, 15, 24, 25, 34, 35, 45, 56, with its shortest-path
metric. This is the complete tripartite graph K\_{1,1,4} on {0, …, 5}, with a pendant vertex 6 attached to 5.

    D = A\_1 = [[0,2,2,2,1,1,2],
               [2,0,2,2,1,1,2],
               [2,2,0,2,1,1,2],
               [2,2,2,0,1,1,2],
               [1,1,1,1,0,1,2],
               [1,1,1,1,1,0,1],
               [2,2,2,2,2,1,0]]

**Theorem.** ℘(X) = 1, D is invertible (det D = 32), and D⁻¹1 = (½, ½, ½, ½, −1, −1, 0). So
⟨A\_℘⁻¹1, 1⟩ = 0, but the entry at vertex 6 is 0. Conjecture 6.3.2 is false.

**Proof.**
- 1-negative type: put ζ₆ = −(ζ₀ + … + ζ₅). Then

  −Σ d\_ij ζ\_i ζ\_j = 4(ζ₀ + ζ₁/2 + ζ₂/2 + ζ₃/2 + 3ζ₄/4 + ζ₅/2)² + 3(ζ₁ + ζ₂/3 + ζ₃/3 + ζ₄/2 + ζ₅/3)²
  + (8/3)(ζ₂ + ζ₃/4 + 3ζ₄/8 + ζ₅/4)² + (5/2)(ζ₃ + 3ζ₄/10 + ζ₅/5)² + (2/5)(ζ₄ − ζ₅)² ≥ 0.
- No p-negative type for p > 1: take α = (1,1,1,1,−2,−2,0). Distances are 1 or 2, so
  Σ d\_ij^p α\_i α\_j = −24 + 12·2^p, which is > 0 for p > 1.
- Hence ℘ = 1. Also D·(½,½,½,½,−1,−1,0) = 1, and D has the explicit rational inverse in the Lean file.
  So D⁻¹1 = (½,½,½,½,−1,−1,0), which sums to 0 and vanishes at vertex 6. ∎

Why it happens: the subspace {0, …, 5} already has ℘ = 1 with critical vector supported on it. The extra point 6
has distance row (2,2,2,2,2,1) to it, whose pairing with that vector equals the same constant 2. So the
extended solution puts weight 0 on vertex 6. Removing vertex 6 does not raise ℘, contrary to the
motivation of the conjecture.

## Lean verification

`lean/SanchezCritical.lean` (137 lines, sha256 d53643118e6b4a63a23aa195127c3c04f4ddf5dbb10ed55da3946d1b19c4faa6). Lean 4.36.0 with Mathlib; it compiles in about 8 s.
It uses only the standard axioms (propext, Classical.choice, Quot.sound), with no sorry and no native\_decide.

- `dN_metric`, `dN_graph`: the matrix is a metric, and it is the shortest-path metric of the graph whose
  edges are the distance-1 pairs.
- `NegType p`: Σ\_{i,j} d\_ij^p ζ\_i ζ\_j ≤ 0 for all ζ with Σζ = 0, with the convention 0^p = 0 (also at p = 0).
- `wp` := sSup {p ≥ 0 | NegType p}, and `wp_eq_one : wp = 1`.
- Headline `sanchez_6_3_2_false`: wp = 1, det D ≠ 0, D\_ij = d\_ij^wp, Σ\_i (D⁻¹1)\_i = 0 and (D⁻¹1)\_6 = 0.

## Computations

- `search_graphs.py` computes ℘ by bisection for all connected graphs with at most 7 vertices (graph atlas).
  It lists those where ⟨A\_℘⁻¹1, 1⟩ = 0 with a zero entry. Eight such 7-vertex graphs turn up, seven of
  them with ℘ = 1. None have 6 or fewer vertices.
- `verify_exact.py` checks the example in exact arithmetic; `sos_certificate.py` derives the squares above.

## Earlier work

- The conjecture is from Sánchez's 2014 thesis (read in full text; the statement above is quoted from Section 6.3). His 2012 JMAA paper (arXiv:1108.0451) does not contain it.
- The thesis's motivation came from metric trees (Conjecture 6.3.1 and the tree graphs of Conjecture 6.2.1). Our example is not a tree, so the conjecture restricted to metric trees is still open.
- No treatment found (searched 29 December 2026): GitHub issues and code ("supremal p-negative type", "critical vector", "critical simplex"), indexes of AI-written preprints and results, DataCite, OpenAlex (the works on p-negative type from 2012 on, reading those on arXiv), and DeepMind's formal-papers, which formalizes the definitions of the supremal p-negative type paper but not this conjecture.
