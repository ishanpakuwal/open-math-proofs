# Nine distances determine a convex cube

**AI-assisted proof (Claude)**

## Question

Borisov, Dickinson and Hastings, *A congruence problem for polyhedra*, Amer. Math. Monthly 117 (2010) 232–249
(arXiv 0811.4197), show that a cube is determined by 9 distance-or-angle measurements, and that "10 distance
measurements (no angles used) suffice". They then write: "we do not know whether either of the results for the cube
(9 measurements, or 10 distance measurements) is best possible."

**Answer for the distance half: the authors' 10 is not best possible; 9 distances are enough.** Nine distances
between vertices determine the cube among all convex hexahedra with the cube's combinatorics, globally (not only
near the cube). The full theorem is checked in Lean (below).

What stays open: whether **8** distances can ever suffice (our screen of all choices of 8 is a computation at the
cube and proves nothing), and the authors' other question, whether 9 mixed measurements (distances and angles) are
best possible, which is answered here only locally and only for a non-face angle (Remarks). Convexity cannot be dropped: non-convex hexahedra with planar faces and
the same nine distances exist.

## Setting and statement

Label the vertices by v = x + 2y + 4z, with (x, y, z) in {0,1}³. A *hexahedron* is a set of eight points
P0, …, P7 in ℝ³ whose six quadrilaterals {0,1,3,2}, {4,5,7,6}, {0,1,5,4}, {2,3,7,6}, {0,2,6,4}, {1,3,7,5} are
planar (the faces of the cube). It is *convex* if, for every face, the four vertices not on it lie strictly on
one side of its plane.

**Theorem.** Let P be a convex hexahedron with

    |P0P1| = |P0P2| = |P3P7| = |P5P7| = |P6P7| = 1,   |P0P3| = |P0P5| = |P0P6| = |P5P6| = √2.

Then P is congruent to the unit cube (Pv ↦ (x, y, z)).

These are five edges and four face diagonals. The proof uses only five of the six faces being planar
(1375, 2376, 4576, together with 0154 and 0264 at the end; face 0132 is never used), and convexity only in
Step 1, as three side conditions. Without them the theorem fails: other hexahedra (planar faces,
non-convex) have the same nine distances. A numerical search finds many such hexahedra (code/gs3.py, code/fam.py).

## Proof

Put xi = Pi − P7, e1 = x5, e2 = x6, p = x3, o = x0.

**Setup.** |e1| = |e2| = 1 and |e1 − e2|² = 2 give e1 ⊥ e2; |p| = 1. From |o − e1|² = |o − e2|² = 2,
o·e1 = o·e2 =: s and |o|² = 1 + 2s. From |o − p|² = 2, o·p = s. Put a = p·e1, b = p·e2, and let n be a unit
normal to e1, e2, so that p = (a, b, c) and o = (s, s, t) in the orthonormal basis e1, e2, n. Then

    t² = 1 + 2s − 2s² =: T,   a² + b² + c² = 1,   s(a + b) + tc = s.                       (1)

Since 7, 3, 5 span a face, p ≠ ±e1, so 1 + a > 0; likewise 1 + b > 0.

**Step 1 (s > 0).** P3 is off the plane of face 4576 (the plane through 7 spanned by e1, e2), so c ≠ 0;
reflecting in that plane if needed, c > 0. Convexity puts P0 on the same side of that plane as P3: t ≥ 0.
The side of a point X = (x, y, z) relative to the plane of face 1375 is the sign of det(e1, p, X) = bz − cy. P0
and P6 are on the same side, so (bt − cs)(−c) ≥ 0, that is bt ≤ cs. Likewise, for face 2376 (det(e2, p, X) =
cx − az), with P0 and P5 on the same side: at ≤ cs. Suppose s ≤ 0. If t > 0, then a, b ≤ cs/t ≤ 0, so 1 − a − b ≥ 1 and (1) gives
tc = s(1 − a − b) ≤ 0, contradicting tc > 0. If t = 0,
then 0 = bt ≤ cs gives s ≥ 0, so s = 0 and T = 1 ≠ t². Hence s > 0.

**Step 2 (s ≥ 1 + a and s ≥ 1 + b).** P1 lies in the plane of face 1375, which passes through P7, so
x1 = αe1 + βp. From |o − x1|² = 1:

    2s(α + β) = 2s + α² + β² + 2aαβ = 2s + (1 + a)w²/2 + (1 − a)(α − β)²/2,   w = α + β.      (2)

So (1 + a)w²/2 − 2sw + 2s ≤ 0. Multiplying by 2(1 + a) > 0 gives ((1 + a)w − 2s)² ≤ 4s(s − 1 − a), and s > 0
gives s ≥ 1 + a. The same argument with P2 and face 2376 gives s ≥ 1 + b.

**Step 3 (s = 1, a = b = 0).** Put u = a + b, so u ≤ v := 2s − 2. From T ≥ 0, s ≤ (1 + √3)/2, so
s² − s − 1 < 0. From (1) and Cauchy–Schwarz, s²(1 − u)² = t²c² = T(1 − a² − b²) ≤ T(1 − u²/2). So
f(u) := s²(1 − u)² − T(1 − u²/2) ≤ 0. Now f(u) = ((1 + 2s)/2)u² − 2s²u + s² − T, and

    f(v) = (s − 1)²,   f(u) − f(v) = (u − v)·[(1 + 2s)(u + v)/2 − 2s²].

For u ≤ v the bracket is at most (1 + 2s)v − 2s² = 2(s² − s − 1) < 0, so f(u) − f(v) ≥ 0, with equality only
when u = v. Therefore (s − 1)² = f(v) ≤ f(u) ≤ 0. So s = 1 and u = v = 0. With a, b ≤ s − 1 = 0 this gives
a = b = 0. Then T = 1, so t = 1 (t ≥ 0), and (1) gives c = 1. So p = n, o = e1 + e2 + p, and e1, e2, p are orthonormal.

**Step 4 (P1, P2).** With s = 1 and a = 0, Step 2's inequality becomes (w − 2)² ≤ 0, so w = 2. Then (2) reads
4 = 2 + α² + β², so α = β = 1 and x1 = e1 + p. Likewise x2 = e2 + p.

**Step 5 (P4).** P4 lies in the plane of face 4576: x4 = γe1 + δe2. It lies in the plane of face 0154, which is
x0 + span(x1 − x0, x5 − x0) = e1 + e2 + p + span(e2, e2 + p), so its e1-coefficient is 1: γ = 1. Face 0264 gives,
in the same way, δ = 1. So x4 = e1 + e2.

So (x0, …, x7) = (e1+e2+p, e1+p, e2+p, p, e1+e2, e1, e2, 0) with e1, e2, p orthonormal: the unit cube. ∎

## Lean

Folder lean/ is a Lake project (Lean 4.36 + Mathlib v4.36.0, 367 lines; `lake exe cache get`, then `lake build`; standard axioms only, no native_decide).

- `CB.main`: for P : Fin 8 → ℝ³ with `NineDistances P` (the nine squared distances), `PlanarFaces P` (each face's
  fourth vertex lies in the plane of its other three) and `Convex P` (for each face, any two vertices off it lie
  strictly on the same side of its plane, via the sign of a 3×3 determinant), all 28 squared distances equal
  those of the unit cube. Equal distance matrices mean congruence (a classical fact, not formalised here).
- `CB.cube_ok`: the unit cube satisfies all three hypotheses.
- `CB.core`: the stronger form used inside, with only five faces planar and only three strict side conditions
  (P0 and P3 for face 4576, P0 and P6 for face 1375, P0 and P5 for face 2376).

The Lean proof follows the hand proof in Gram form: each determinant product used in Steps 1–3 is rewritten by
Cauchy–Binet as a polynomial in the inner products, Step 2 uses det(u,v,w)² ≤ Gram(u,v)·|w|², and Steps 4–5
expand every vertex in the orthonormal frame e1, e2, p.

## Remarks

- **Local rigidity for this and other choices.** Before the global proof, all C(28, 9) = 6,906,900 choices of
  nine vertex distances were screened at the cube (code/en.py, code/cls.py): 445,192 have a dependent Jacobian on
  the 12-dimensional space of hexahedra near the cube, in 9,903 classes under the 48 symmetries. For 12 classes
  a second-order test shows local determination: one self-stress, and its quadratic form is positive definite on
  the 4-dimensional space of first-order flexes. All 12 were checked in exact rational arithmetic
  (code/exact.py, output code/exact_all.txt). The design above is one of them. For three of the 12 classes, this
  one included, random search found no other convex hexahedron with the same distances; the other nine classes
  have convex non-congruent hexahedra with the same values, so they determine the cube only locally.
- **Why nine can be enough when the space has 12 dimensions.** Hexahedra with the cube's combinatorics form a
  12-dimensional space up to congruence. The nine distances define a map to ℝ⁹ whose nearby fibres are generically
  3-dimensional, but the cube's fibre among convex hexahedra is a single point. The cube sits at the boundary of the
  image: Steps 2 and 3 are inequalities that are tight only at the cube, as in the authors' own 10-distance
  argument.
- **Eight distances.** Of all C(28, 8) = 3,108,105 choices, none has a single self-stress with a definite
  second-order form at the cube (code/so8.py). This is a computation, not a proof that eight distances never suffice.
- **Eight mixed measurements, locally (exact computation, not in Lean).** The seven distances 01, 02, 16, 17, 34,
  35, 36 together with the right angle at vertex 4 between 40 and 47 determine the cube *locally*, in the sense of
  the paper's "locally near P". The angle is written as (P0 − P4)·(P7 − P4) = 0, which has the same level set. The
  check is exact (code/eight/exact8.py): one self-stress, a 5-dimensional flex space, and leading minors −400/9,
  1472/3, −3584/3, 29696/9, −65536/9, so the form is negative definite. This is **not** a global answer: other
  strictly convex hexahedra have the same eight values (code/eight/gs8.py found 289 in 3,000 random solves). The
  angle is not a face angle, since vertices 0, 4 and 7 do not share a face, and 16 and 34 are space diagonals. The
  authors' own 9 measurements use distances and face angles, so under that reading their 9-measurement question stays
  open. This design was found by screening every choice of 7 distances plus 1 angle; choices with two or more angles
  were not screened (code/eight/README.md).

## Prior work

Searches (GitHub issues, code and READMEs for the arXiv id, authors and topic words; Z. He's index; the
MathNotSlop, 12fn, Toolblox, lostden, kolinhuang0427 and icyklop catalogues; OpenAlex title search and the five
OpenAlex citers of the Monthly paper) found no answer to the cube question. We found no earlier proof.
