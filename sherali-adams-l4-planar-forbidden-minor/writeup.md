# A planar forbidden minor for the quadruplet LP relaxation

**AI-assisted proof (Claude)**

**Source.** M. Rowland, A. Pacchiano, A. Weller, "Conditions beyond treewidth for tightness of higher-order LP relaxations", AISTATS 2017 (PMLR 54), Sec. 5.4. U4 is the set of minimal forbidden minors for the property "LP+L4 is tight for every valid potential" of binary pairwise models (minor-closed by Weller 2016). The paper shows U4 ∩ T4 = {K5} and says U4 "must contain at least one other forbidden minor, which we cannot yet identify", with an argument that assumes P ≠ NP; it suggests a large grid.

Here L4(G) is the Sherali-Adams quadruplet polytope: moments y_T, |T| <= 4, over all variables, with y_∅ = 1 and every 4-subset carrying a nonnegative distribution; LP+L4 is tight on G if, for every objective on node and edge terms of G, the LP value equals the integer optimum.

## Theorem 1 (explicit non-tight planar graph)

Let S7 be the octahedron on {0,1,3,4,5,6} (non-edges 01, 34, 56) with a new vertex 2 joined to the face {0,4,6}: edges 02 03 04 05 06 13 14 15 16 24 26 35 36 45 46 (graph6 `FUz^o`). S7 is a planar triangulation with treewidth 4 and no K5 minor, and LP+L4 is not tight on S7.

Certificate ([scripts/cert7.py](scripts/cert7.py), [scripts/cert7.json](scripts/cert7.json), exact rational arithmetic): minimise
f(x) = 4x0 + x1 - 2x2 - x4 - x6 + Σ w_e x_i x_j, with w on the edges in the order above = (-2,-1,-1,-1,-1,-1,1,-1,1,2,2,1,-1,-1,1).
Over all 128 points of {0,1}^7 the minimum is -2. The rational point y in `cert7.json` (denominators 20) lies in L4 (every one of the 35·16 probabilities is >= 0, smallest 0) and has value -11/5 < -2.

**Lean.** [lean/S7NotTight.lean](lean/S7NotTight.lean) (69 lines, Lean 4 core, no Mathlib, `decide +kernel`, no `native_decide`; `#print axioms not_tight` gives only `propext`) checks this certificate: with moments scaled by 20, `inL4` (y_∅ = 1 and every Möbius probability p(S,x) ≥ 0 for |S| ≤ 4), LP value -44/20 = -11/5, and f ≥ -2 on all 128 points with f = -2 attained. Planarity, treewidth 4 and the absence of a K5 minor are not in Lean (by hand and [scripts/tw.py](scripts/tw.py)). The minimality status below (Theorem 2) is by hand and computation, not Lean.

## Theorem 2 (status of minimality)

Every proper minor of S7 is a minor of S7/e or S7 - e for an edge e.
- Contractions: S7/02, S7/24, S7/26 are the octahedron, which is tight (paper's Thm 12; also our exact cdd check: 5,864 valid inequalities of COR(octahedron), none violated by L4). Every other contraction has treewidth <= 3, so it is tight (Wainwright-Jordan).
- Deletions of 03, 05, 13, 14, 15, 16, 35, 36, 45 leave treewidth 3: tight.
- Deletions of 02, 24, 26: vertex 2 has degree 2 and lies on an edge of the octahedron, so the graph is a 2-sum of the octahedron and a triangle along an edge. Along an edge, (y_i, y_j, y_ij) fixes the joint law, so two distributions on the pieces can be glued by conditional independence. Since proj L4 restricts to proj L4 of each piece and both pieces are tight, this case is tight.
- Deletions of 04, 06, 46 (one isomorphism class, graph6 `FqL~o`, 7 vertices, 14 edges, treewidth 4): NOT SETTLED.

**Consequence (proved).** S7 is not L4-tight, so it contains a minimal forbidden minor M ∈ U4, and M is planar (a minor of a planar graph) and is not K5. By the cases above, M is S7 itself or a minor of `FqL~o`. So U4 contains a planar graph on at most 7 vertices other than K5. We do NOT claim that S7 itself is minimal.

**Evidence on the open case (not a proof).** (a) Splitting `FqL~o` along its degree-3 vertex 0 (neighbours 1, 2, 6) reduces tightness to: for every y in L4 there is s = (s12, s126) satisfying 7,024 linear rows (48 from COR of the K4-minus-edge piece on {0,1,2,6}, 6,976 from the exact cdd description of COR of the octahedron on 1..6 with the triple 126). The reduction was checked on S7 (free s: feasible; s12 fixed to y12: infeasible, as S7 requires). (b) 1,138 random vertices of L4(`FqL~o`) were all feasible. (c) By switching symmetry it suffices to check the tangent cone at 0; by Helly in R^2 this is 120 mixed-integer programs. In partial runs (floating point HiGHS, not exact), 25 of the 120 were attempted: 14 solved to optimality with value 0 (no violation), 11 found no violation within 600 s but were not proved; 95 not run ([scripts/milp_runs.log](scripts/milp_runs.log)). (d) Heuristic searches for violated inequalities found none.

## Theorem 3 (unconditional, every r)

For every r there is k_r = O(r log r) with LP+L_r not tight on the k×k grid for k >= k_r: tightness gives xc(COR(G)) <= 2^r C(n,r), while Aboulker-Fiorini-Huynh-Macchia-Seif (arXiv 1806.00541, Thm 6) give xc(COR(G)) >= 2^{c' tw(G)} on planar graphs. So every U_r (r >= 4) contains a planar graph. (Short consequence of their theorem; those authors thank Rowland and Weller for discussing the link.)

## Earlier claims

Related, and earlier: Blake Stone, *Sharp linear Handelman and local-marginal rank of square grids* (AI-assisted, GitHub repository blakestone-x/math, folder Optimization/Rowland-Pacchiano-Weller-Sharp-Planar-Grid-Hierarchy-Rank-20261225, 25 December 2026), gives an explicit construction showing that the level-t relaxation fails on square grids of side O(t), for every t including t = 4, and notes that this answers the grid direction of Rowland, Pacchiano and Weller's Section 5.4. So the existence of a planar graph other than K5 in U4, and a Theorem 3-type statement for grids, were claimed before this note (we have not checked that proof). It does not identify a small member of U4. What is new here is the explicit 7-vertex planar graph S7, with its Lean-checked certificate, and the bound "at most 7 vertices" for a planar member of U4.

Also searched: the 9 works citing the AISTATS paper (OpenAlex; Rowland's 2018 Cambridge thesis among them, not read), GitHub issue, code and README searches, indexes of AI-written preprints and results, and DataCite (Zenodo). Nothing else found.

## Files
All in [scripts/](scripts/) except the Lean file: cert7.py / cert7.json (certificate), [lean/S7NotTight.lean](lean/S7NotTight.lean) (Lean check of Theorem 1), cddcheck.py + cddf.py (cdd gmp facet check vs L4 LP), sa.py (L_r LP), tw.py (exact treewidth), p2.py + dec.py + valid.py (split of `FqL~o` and its check on S7), milp.py + lmilp.py + milp_runs.log (the 120 programs; partial). Other helper scripts used along the way: cone.py, fac.py, stream.py, ver7.py.
