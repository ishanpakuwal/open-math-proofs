# A rational hollow 3-simplex with a lattice vertex and lattice width 25/8 > 3

**AI-assisted proof (Claude)**

## The question
G. Codenotti and F. Santos, "Hollow polytopes of large width", Proc. AMS 148 (2020) 835–850 (arXiv 1812.00916), Section 6 of the arXiv version ("A hollow lattice 404-simplex of width 408"). To build a hollow lattice simplex of width larger than its dimension with their direct-sum theorem (Section 2 of their paper), they need "a rational hollow simplex with the origin as a vertex and of width larger than its dimension, which can be found in dimension four. We do not know whether one exists in dimension three."

## Answer: yes
Let

  S = conv{ 0, (−9, −26, 4)/8, (9, −13, −3)/8, (16, −14, 23)/8 } ⊂ ℝ³.

S is a rational simplex with the origin (a lattice point) as a vertex, and 8S is a lattice simplex.

1. **Hollow.** No point of ℤ³ lies in the interior of S.
2. **Width.** For every nonzero f ∈ ℤ³, max_S f − min_S f ≥ 25/8, with equality for f = (1, −1, −1). So the lattice width of S is 25/8 > 3.

## Proof (finite check, exact rational arithmetic)
Write v1, v2, v3 for the nonzero vertices and E for the 3×3 matrix with rows v1, v2, v3 (det E ≠ 0).
- Hollowness: x is interior iff the barycentric coordinates λ = x E⁻¹ satisfy λ_k > 0 and λ1+λ2+λ3 < 1. Every such x lies in the bounding box of the vertices, [−2, 2] × [−4, 0] × [−1, 3], and checking its 125 integer points exactly shows none is interior.
- Width: suppose f ∈ ℤ³ has width at most 3. Then |f·v_k| ≤ 3 for k = 1, 2, 3 (the origin is a vertex), so f = E⁻¹ t with |t_k| ≤ 3. This gives |f_1| ≤ 2, |f_2| ≤ 1, |f_3| ≤ 2. Checking these 75 vectors exactly shows none has width ≤ 3. The smallest width over the box is 25/8, at f = (1, −1, −1).
Script: code/ver.py (Python fractions). `python3 code/ver.py "$(cat code/d8.json)"` prints no interior points, no functional of width ≤ 3, and minimum width 25/8.

A second example with denominator 20 and width 31/10: code/c0.97.json.

## Lean
lean/HollowSimplex.lean (259 lines, SHA-1 606b9b44fc71, standard axioms only, no sorry, no native_decide). It uses general definitions: `S := convexHull ℝ {0, v1, v2, v3}` in `Fin 3 → ℝ`; hollow means no integer point lies in the topological `interior S`; `widthIn S f := sSup (f '' S) − sInf (f '' S)`; and `latticeWidth S := sInf {widthIn S f | f ∈ ℤ³, f ≠ 0}`. Theorem `HollowSimplex.main`: `(∀ z, pt z ∉ interior S) ∧ latticeWidth S = 25/8 ∧ 3 < latticeWidth S`. How it works: S lies in the polyhedron cut out by the four facet inequalities. An interior point makes every facet functional strictly positive: move a little in a direction that decreases that functional and stay inside S. A box bound and a case split then finish. The lower bound on the width comes from an integer lemma (box for f plus a case split). The upper bound uses the half-spaces f₀ ≤ 25/8 and f₀ ≥ 0 containing S, where f₀ = (1, −1, −1).

An independent exact check also found exactly three lattice points on the boundary of S: 0, (0, −2, 1) and (1, −2, 2).

## Corollary (by hand, from the authors' direct-sum theorem)
Codenotti–Santos direct-sum theorem (Section 2): for convex bodies C_i containing the origin and k_i > 0, C = ⊕ k_i C_i is (1) a lattice polytope if every k_i C_i is, (2) a simplex with a vertex at the origin if every C_i is one, (3) of width min_i k_i·width(C_i), and (4) hollow if every C_i is hollow and Σ 1/k_i ≥ 1. Take 8 copies of S, each dilated by k = 8 (so each 8S is a lattice simplex and Σ 1/k = 1). Their theorem then gives a hollow lattice 24-simplex, with a vertex at the origin, of width 8·25/8 = 25 > 24. This is better than their 404-simplex of width 408. It is not a record, though. Dimension 10 is already known: Doolittle–Katthän–Nill–Santos (arXiv 2103.14925) have empty, hence hollow, lattice simplices of width 11 in dimension 10.

## How it was found, and limits
Local search over simplices conv(0, v1, v2, v3) maximizing lattice width under hollowness. The local maxima found have width about 3.211. Rounding to denominators 8 to 20 keeps width > 3. Denominators 2 to 7 near these maxima gave width exactly 3 at best. A denominator-D example would give a hollow lattice 3D-simplex of width > 3D, so D ≤ 3 would beat the dimension-10 record. That case is open and was not searched exhaustively.

## Prior-claims search (1 Jan 2027)
We found no earlier answer. Searched: OpenAlex title search and the citers of the paper, including arXiv 2612.23622 (which proves that the flatness constant in dimension three is 2+√2; it does not treat simplices with a lattice vertex) and Mayrhofer–Schade–Weltge (arXiv 2111.08483); He's index; GitHub code, README and issue searches (teorth/optimizationproblems constant 73a is the flatness constant itself, not this variant); RobertHildebrand/AI-papers open-problem list; isitsolved; blakestone. **Not read:** Codenotti's PhD thesis, "Covering properties of lattice polytopes" (FU Berlin 2020, refubium, blocked here). It might discuss this question.

## Note: denominators 2 and 3 (would beat the dimension-10 record; not settled)
- Denominator 2: width above 3 would mean width at least 7/2 (the width is a multiple of 1/2). That is above 2+√2, so it is impossible if Liu's unrefereed theorem Flt(3) = 2+√2 (arXiv 2612.23622) holds. The published bound Flt(3) < 3.972 does not rule it out.
- Denominator 3: this needs width exactly 10/3, since 11/3 > 2+√2. About 600 randomized local searches over hollow simplices with a lattice vertex all end at width ≤ 3.2131; long refinements converge to about 3.2131. So 10/3 looks out of reach, but there is no proof.
