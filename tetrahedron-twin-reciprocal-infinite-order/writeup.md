# The reciprocal and twinning involutions of tetrahedra do not compose to a map of finite order

**AI-assisted proof (Claude)**

## The question

T. F. Havel, *An Extension of Heron's Formula to Tetrahedra, and the Projective Nature of Its Zeros*, arXiv:2204.08089 (math.MG, cross-listed in gr-qc and math.CO; v12, 24 May 2025). Part IV, last appendix ("Two involutions on tetrahedra, non-degenerate and otherwise"), defines two involutions on tetrahedra:

* the **reciprocal**: for a non-degenerate tetrahedron it is Fiedler's inverse up to scale. In terms of the interior areal Gram matrix `G_int` (the paper's Eq. (intgramat): the Gram matrix of the three bivectors `AB×CD`, `AC×BD`, `AD×BC`), the reciprocal has interior areal Gram matrix proportional to `G_int^{-1}` (the paper's pseudo-inverse);
* the **twin** (Definition 7): swap the natural parameters in the three opposite pairs (`u↔z`, `v↔y`, `w↔x`). By Proposition 8 in the same appendix, the twin keeps the three interior (medial parallelogram) areas and replaces each face area `a` by `Σ/2 − a`, where `Σ` is the total surface area.

The paper notes that the two maps do not commute and that their compositions are not involutions, and then states:

> **Conjecture 9.** The two compositions of the reciprocal and twinning involutions have finite orders.

(The author adds that this "is most likely wistful thinking", and that the alternative is "a kind of a chaotic trajectory through tetrahedron space".) The two compositions are conjugate, so they have the same order.

## The result

**Theorem.** Conjecture 9 is false. For every `k ≥ 1` there is a non-degenerate tetrahedron `T_0` such that:

1. chains `T_0, W_0, T_1, W_1, …, T_k` of non-degenerate tetrahedra exist in which each `W_i` is a twin of `T_i` (Definition 7: its natural parameters are those of `T_i` with `u↔z`, `v↔y`, `w↔x`, where the natural parameters are those of Part II, Definition 2: `u = 2|ABN|` with `N` the point where the in-sphere touches a face through `AB`, and so on) and each `T_{i+1}` is a reciprocal of `W_i` at some positive scale; and
2. for **every** such chain, `T_k` is not similar to `T_0`.

So "twin, then reciprocal" (and hence also "reciprocal, then twin") has infinite order, even on tetrahedra up to similarity, and whatever positive scale is used for the reciprocal.

*Similarity* here keeps the vertex labels: `T'` is similar to `T` when all six squared edge lengths of `T'` are `c` times those of `T` for one `c > 0`, edge by edge (`AB` with `AB`, and so on). Reflections are allowed. The paper's involutions are defined on labelled tetrahedra (the natural parameters belong to labelled edges), so this is the natural reading.

*Relabelling does not rescue the conjecture* (argument by hand, not in Lean). Twin and reciprocal both commute with relabelling the vertices (the twin swaps the parameters of opposite edges, a pairing every relabelling keeps; the reciprocal is defined without reference to labels), and both send similar tetrahedra to similar ones. Suppose that for some `k`, `Φ^k(T)` were similar to a relabelling `σ_T(T)` of `T` for every `T`. Then `Φ^{2k}(T)` is similar to `Φ^k(σ_T T) = σ_T Φ^k(T)`, hence to `σ_T² T`, and by induction `Φ^{jk}(T)` is similar to `σ_T^j T`. Every permutation of four labels has order dividing 12, so `Φ^{12k}(T)` would be similar to `T` with labels kept, for every `T`. The Theorem with `12k` in place of `k` rules this out. So "twin, then reciprocal" has infinite order on unlabelled similarity classes too.

## How it is proved

Write a tetrahedron, up to isometry, as its interior areal Gram matrix `P = G_int` (6 numbers). The four squared doubled face areas are linear in `P`:
`Q1 = (tr P − 2p12 − 2p13 + 2p23)/4`, `Q2 = (tr P + 2p12 + 2p13 + 2p23)/4`, `Q3 = (tr P + 2p12 − 2p13 − 2p23)/4`, `Q4 = (tr P − 2p12 + 2p13 − 2p23)/4`
(`|AB×AC|² = Q1`, `|AB×AD|² = Q2`, `|AC×AD|² = Q3`, `|BC×BD|² = Q4`), and the seven areas determine `P`. With `A_i = √Q_i`, the twin is the Gram matrix with the same diagonal and

`p12' = A1A4 − A2A3`, `p13' = A1A3 − A2A4`, `p23' = A3A4 − A1A2`;

one checks that its face areas are exactly `Σ/2 − a_i`, as Proposition 8 requires.

The natural parameters are defined in Part II, Definition 2, by contact triangles: with `N` the point where the in-sphere touches face `ABC`, `u = 2|ABN|` (and the same for the touch point on face `ABD`). We prove in Lean that this equals the paper's rational formula `u = ((2|ABC| + 2|ABD|)² − 16|AB|CD|²)/(2s)`, `s` twice the surface area, for all six edges. The in-centre is `I = Σ F_X·X / Σ F_X` (each vertex weighted by the area of the opposite face; we check that it lies on the inner side of every face plane at the same distance `|6V|/(2Σ F)`), and the touch point is the foot of the perpendicular from `I`. Then `|AB × AN|·|n| = |(AB × AI)·n|` for the face normal `n = AB × AC`, which gives `u = (|n||m| + n·m)/(2Σ F)` with `m = AB × AD`; and `n − m = AB × CD` turns this into the formula above.

Conversely (proved in Lean), any tetrahedron whose natural parameters are those of `T` swapped has exactly this Gram matrix: the natural parameters determine the seven areas, through the identities `u + v + x = 2·area(ABC)` etc. and `16·area(AB|CD)² = (v+w+x+y)² − 4uz` etc., which hold because of Yetter's identity `ΣF² = 4ΣI²`. The reciprocal is `P ↦ P^{-1}`. So `Φ(P) = (twin P)^{-1}`, an explicit map homogeneous of degree −1.

1. **A fixed shape.** The tetrahedron `P0` with vertices `(0,0,0)`, `(−1, 1/2, −1)`, `(−1, −1/2, −1)`, `(−2, 0, 0)` (four edges 3/2, the opposite pair 2 and 1) has `G_int = [[5,3,0],[3,5,0],[0,0,4]]`. Its faces have `Q = (2, 5, 5, 2)`, its twin is `[[5,−3,0],[−3,5,0],[0,0,4]]`, and `Φ(P0) = P0/16`. So `P0` is similar to its image, and `Φ²(P0) = P0`.
2. **An invariant family.** The matrices `[[a,b,e],[b,a,e],[e,e,c]]` are mapped into themselves by `Φ` (there `Q1 = Q4`, which forces `p13' = p23'`). Call the induced map `φ` on `(a, b, c, e)`.
3. **An expanding direction.** At `x0 = (5,3,4,0)`, the derivative of `φ` in the `e` direction is `μ1·e` with `μ1 = √2/(8√5)`, and the other coordinates have zero derivative there. By homogeneity the derivative at `x0/16` is `256·μ1·e`. So along the period-2 orbit `x0, x0/16, x0, …` the derivative multiplies the `e` direction by `256·μ1² = 8/5` every two steps. (Numerically, the derivative of `Φ∘Φ` at `P0` on all six coordinates has eigenvalues `8/5, 5/8, 1, 1, 1, 1`.)
4. **Contradiction.** Suppose `Φ^k(P)` is a multiple of `P` for all tetrahedra near `P0`. Take the tetrahedra `P(s)` with vertices `(0,0,0)`, `(−1, 1/2, −s/8 − 1)`, `(−1, −1/2, s/8 − 1)`, `(−2,0,0)`. They have `G_int = [[5,3,s],[3,5,s],[s,s,4+s²/4]]` and volume `1/3` for every `s`. Then for small `s`, `φ^k` sends `(5, 3, 4+s²/4, s)` to a multiple of itself, so it keeps the ratio `e/c`. Differentiating at `s = 0`, the left side has derivative `π_k/c_k` and the right side `1/4`. Here `π_k` is the product of the eigenvalues met along the orbit (`(8/5)^m` for `k = 2m`, `μ1(8/5)^m` for `k = 2m+1`), and `c_k` is 4 or 1/4. Equality would force `(8/5)^m = 1` with `m ≥ 1`, or `μ1(8/5)^m = 1/16` with `μ1 > 1/16`. Both are impossible. So there are `s` as close to 0 as we like with `Φ^k(P(s))` not a multiple of `P(s)`.
5. **From matrices to tetrahedra.** Along any chain of twins and reciprocals, `G_int(T_i)` is a positive multiple of `Φ^i(G_int(T_0))` (twin and reciprocal commute with positive scaling up to the factor). Similar tetrahedra with kept labels have proportional `G_int`, because each entry of `G_int` is a quadratic form in the squared edge lengths (Binet–Cauchy and polarisation). So no chain can end in a tetrahedron similar to `T_0 = P(s)`.
6. **Chains exist.** Every positive definite matrix is `G_int` of a non-degenerate tetrahedron: take a Cholesky factor `b_0, b_1, b_2` and put the vertices at `0`, `k(b_2×b_0 − b_0×b_1)`, `−k(b_1×b_2 + b_0×b_1)`, `k(b_2×b_0 − b_1×b_2)` with `k² = 1/(2 det b)`. At `s = 0` the matrices `Φ^i(P0)` and their twins are positive definite (they are `P0`, `[[5,−3,0],[−3,5,0],[0,0,4]]` and their sixteenths), so by continuity they stay positive definite for small `s`, and the chain `T_i = Φ^i(P(s))`, `W_i = twin T_i` is made of real tetrahedra.
7. **Scale.** For a reciprocal normalised by any positive factor (as with Fiedler's inverse, whose volume is `4/t`), the iterates differ from those of `Φ` by positive scalars, so the same tetrahedra work.

Numerically, a random tetrahedron's orbit (up to scale) flattens quickly: the ratio of the smallest to the largest eigenvalue of `G_int` falls from 0.02 to 2·10⁻⁷ in six steps (`scripts/check.py`). This is the "chaotic trajectory" alternative the author mentions.

## Lean

`lean/Main.lean` (1,460 lines, Lean 4 with Mathlib; standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), no `sorry`, no `native_decide`; about 45 seconds to check). Contents:

* `gram`: the paper's `G_int` from four points; `face_ABC`, …, `face_BCD`: the four face areas in terms of it; `gram_determined`: the seven areas determine it.
* `face_triangle`: each face area is at most the sum of the other three (from the vector identity `AB×AC = AB×AD − AC×AD + BC×BD` and the triangle inequality); `Q1_pos`: a non-degenerate tetrahedron has a face of positive area.
* `incenter`, `incenter_dist` (the in-centre is on the inner side of each face plane, all at distance `|6V|/(2ΣF)`), `foot`, `tABC`, `tABD`, `tACD` (the in-sphere touch points), `natGeo`: the natural parameters of Definition 2 as contact-triangle areas; `contact` and `geo_u` … `geo_z`, `natGeo_eq`: they equal the rational expressions below.
* `Areas`, `Tet.areas`, `areas_eq`: the seven areas of a tetrahedron from its vertices; `nu … nz`, `natPar`: the paper's natural parameters as functions of the seven areas (`u = ((2|ABC| + 2|ABD|)² − 16|AB|CD|²)/(2s)` etc., `s` = twice the surface area); `swap6`: `u↔z, v↔y, w↔x`.
* `natPar_twin`: the matrix `twin P` has exactly the swapped natural parameters; `recover_face`, `recover_int`, `yetter`: the natural parameters determine the seven areas.
* `IsTwin` (Definition 7, by natural parameters), `IsRecip` (`G_int(T') = κ·G_int(W)⁻¹` for some `κ > 0`), `Similar` (squared edge lengths proportional, labels kept).
* `twin_gram`: if `W` is a twin of `T` (both non-degenerate), then `G_int(W) = twin(G_int(T))`, the formula of Proposition 8.
* `chain`: along a chain, `G_int(T_i)` is a positive multiple of `Φ^i(G_int(T_0))`; `Similar.gram`: similar tetrahedra have proportional `G_int`.
* `realize`: every positive definite matrix is `G_int` of a non-degenerate tetrahedron.
* `conj`, `φ_hom`, `φ_x0`, `diff_x0`, `fderiv_e4`, `iter`: the invariant family, the period-2 orbit and the derivative `μ1` (exact, with square roots).
* `not_finite_order_near`: for `s` arbitrarily close to 0, `Φ^k(P(s))` is not a multiple of `P(s)`; `ev_pd`: positive definiteness near `s = 0`.
* `havel_conjecture9_false`: the Theorem with twins defined through the rational formula; **`havel_conjecture9_false_geo`**: the Theorem above, with twins defined through the contact-triangle natural parameters of Definition 2 (`IsTwinGeo`, equivalent for non-degenerate tetrahedra by `isTwinGeo_iff`).
* Also kept from the first version: `not_finite_order` and `not_finite_order_scaled` (the matrix form).

How the reciprocal is modelled: the paper (Part IV, end of Appendix D) defines the reciprocal through its seven areas, the square roots of the diagonal entries of the pseudo-inverse of `G_int` and of `M·G_int^⊖·M^⊤`, and notes that for non-degenerate tetrahedra it is Fiedler's inverse up to a multiple. Since the four face areas are the linear functions `Q1 … Q4` of `G_int` (`face_ABC` … `face_BCD`) and the seven areas determine `G_int` (`gram_determined`), a tetrahedron has these seven areas, up to one positive factor, exactly when its `G_int` is a positive multiple of `G_int⁻¹`. That is the Lean definition `IsRecip`, with any positive scale allowed. The conjugacy of the two compositions is the paper's own remark. Not done: a single tetrahedron whose orbit is infinite (we expect all but countably many `s` to work, by analyticity, but have not proved it). The relabelling remark above is by hand.

## Earlier work and search

We found no earlier proof or disproof (search of 28 December 2026). Version 12 of the preprint (May 2025), which the author says matches the published installments in The Pi Mu Epsilon Journal, still states Conjecture 9. We searched Havel's later papers, the works citing the paper and his related papers ("Heron's Formula in Higher Dimensions", 2024; "Line-Bound Vectors, Plane-Bound Bivectors, and Heron's Formula for Tetrahedra", 2023), among them the survey arXiv:2612.27755, which cites Havel but does not discuss these involutions. Web search, GitHub, DataCite and Zenodo records and several collections of AI-written results found nothing. Related reading: L. Crane and D. N. Yetter, *Tetrahedral geometry from areas*, [arXiv:1906.12224](https://arxiv.org/abs/1906.12224), which describes a tetrahedron by the same seven areas but does not treat these involutions. The paper's other conjectures (the canonical map for degenerate tetrahedra, the 2:2 relation) are not addressed here.

## Files

* `lean/Main.lean`: the Lean proof (`HavelTwin.havel_conjecture9_false_geo`).
* `scripts/check.py`: numerical checks (face formulas, twin areas, a flattening orbit, the eigenvalues 8/5 and 5/8, the tetrahedra `P(s)`).
