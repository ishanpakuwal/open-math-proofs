# Six measurements never determine a regular hexagon

**AI-assisted proof (Claude)**

**Source.** A. Borisov, M. Dickinson, S. Hastings, *A congruence problem for polyhedra*, Amer. Math. Monthly
117 (2010), no. 3, 232–249, doi 10.4169/000298910X480081 (arXiv:0811.4197). After Theorem 3.11 the authors write:
"Also, it is relatively easy to determine a regular hexagon by 7 measurements, but it is not known if 6 suffice."
(The sentence and Definition 3.1 were checked against the Monthly text, in the author's copy.)

**Answer.** No. For every choice of 6 simple measurements there is a hexagon with the same 6 values as the
regular hexagon that is not congruent to it. For most choices (all but 235,969 of the 1,539,513 hard classes,
see Section 3) such hexagons exist arbitrarily close to the regular hexagon; for the rest we only show one
non-congruent hexagon, and do not claim local failure.

## 1. The question

Label the vertices of a hexagon A0, ..., A5. Definition 3.1 of the paper allows three kinds of *simple
measurements*:

- a distance |AiAj| (15 of these);
- an angle ∠AiAjAk at a vertex Aj (60);
- a *diagonal angle*, the angle between the lines AiAj and AkAl, with i, j, k, l distinct (45).

That is 120 kinds in all, so there are C(120, 6) = 3,652,745,460 ways to choose six of them. We call such a
choice a *design*. A design *determines* the regular hexagon H if every labelled hexagon with the same six values
as H is congruent to H. Theorem 3.9 of the paper says that n points always need at least n measurements, so
6 is the smallest number that could work.

We show that no design determines H: for each design there is a hexagon X with the same six values as H and
X not congruent to H. This holds with angles signed or unsigned: for diagonal angles we follow the branch of
the line angle that is continuous near H, and a hexagon with the same signed values has the same unsigned
values too. Section 3 says for which designs we also get such X arbitrarily close to H.

## 2. Why this is not obvious by counting

A hexagon has 12 coordinates, and the rigid motions (translations and rotations) take up 3 of them. So up to
congruence a hexagon has 9 degrees of freedom. A general hexagon therefore needs 9 measurements, and even 8
cannot work. But the authors find 7 measurements that determine the *regular* hexagon. This is possible only
because H is a special (singular) point. At H some measurements depend on each other to first order, and
second-order effects can pin the shape down.

So a design of six measurements can fail in two ways.

- **Regular designs.** If the six measurements are independent to first order at H (rank 6 at H), the implicit
  function theorem gives a 3-dimensional family of nearby hexagons with the same values. This family contains
  non-congruent ones. These designs are easy.
- **Rank-deficient designs.** If the rank at H is below 6, counting says nothing. The level set through H could
  even be a single point, as the level set {x² + y² = 0} is. These designs are the whole difficulty, and the
  computation below is about them.

## 3. The proof

**Step 1: enumeration.** We go through all 3,652,745,460 designs.

- 2,540,827,980 are *trivial*. Either some vertex is in at most one measurement, so it can slide along a curve, or
  there is no distance, so scaling H keeps every value.
- 1,093,495,780 have rank 6 at H. The smallest pivot accepted was 0.0234 and the largest rejected was 2.3·10⁻¹⁵,
  so the rank decisions are clear-cut.
- 18,421,700 are rank-deficient. Under the 12 symmetries of H they fall into 1,539,513 classes. A solution for
  one design in a class gives a solution for every design in the class.

A second program with its own code gives exactly the same four numbers: its own measurement list, analytic
gradients, Gram–Schmidt against the rigid motions, and its own orbit count. For it the smallest kept residual
was 0.044 and the largest dropped 2.4·10⁻¹⁵.

**Step 2: one certificate per rank-deficient class.** For every class we found a point x* where all six
measurements hold. To find x*, we keep a set S of vertices exactly at their positions in H. The remaining
vertices are found by Newton's method, together with extra linear equations ("slices") that make the system
square. An angle measurement that follows exactly from other measurements through the directions of the 15
lines is removed first. An independent checker then proves that a true solution lies near each x*. The
checker:

- rebuilds the measurement list from scratch;
- works to 40 significant digits with exact analytic gradients;
- checks the Newton–Kantorovich condition h = β·L·η ≤ 1/4, with explicit Hessian bounds on a ball of radius
  10⁻⁶ (2/|w| for a distance, 2/|w1|² + 2/|w2|² for an angle) and a rounding term added to β;
- requires that some pairwise distance of x* differs from that of H by more than 4r, where r bounds the distance
  from x* to the true solution.

So the true solution is a hexagon with the same six values as H and not congruent to H. Every true solution is also a strictly convex hexagon in the order A0, ..., A5. At the
certified points the smallest cross product of consecutive edges over all certificates is 0.0012, while a move
of size r < 10⁻⁶ changes a cross product by at most 2r(|u|+|v|) + 4r² < 10⁻⁵, so all cross products stay
positive and the turning number stays 1 (the current check.py tests exactly this; the 213 certificates that
replaced non-convex ones were run through it). One distance is
always measured, which fixes the scale. The certified hexagons are fairly close to H (largest vertex
displacement: median 0.027, 99th percentile 0.21, maximum 0.94, for side length 1), but a certificate gives
one hexagon, not a family through H.

Every class gets either such a certificate or an exact family:

- **1,539,477 classes** have a certificate that passes the checker;
- **36 classes** lie where the level set is singular, so Newton's method cannot be certified there. Each has an
  explicit exact family of solutions, checked symbolically in rational arithmetic:
  - *translation*: move a subset of the vertices along a line direction of H, so that every measured line keeps
    its direction;
  - *shear*: apply x ↦ x + s(w·x)v, where v is the common direction of the measured segments and w ⊥ v. This keeps
    all parallel pairs parallel and all measured lengths the same;
  - *circle*: keep all six vertices on the circumcircle with A0A3, A1A4, A2A5 as diameters. By the inscribed angle
    theorem, all the measured angles stay the same.

Each family passes through H and contains non-congruent hexagons arbitrarily close to it.

So every one of the 3,652,745,460 designs fails, and six measurements never determine the regular hexagon,
even among strictly convex hexagons: the certified hexagons are strictly convex, and every family through H
(trivial, rank 6 or exact) contains strictly convex hexagons near H, since strict convexity is an open
condition. This completes the proof.

**Local failure.** It is shown for the trivial designs (sliding or scaling), the rank-6 designs (implicit
function theorem), and every rank-deficient class contained in an exact path family through H. Going over
all classes with exact rules (`code/pathcount2.py`): rotating a subset of the vertices about the centre covers
498,969 classes, translating a subset along a line direction 804,362 more, and a stretch x ↦ x + t(x·e)e 213
more (the 36 classes of the exact list are among these). So 1,303,544 of the 1,539,513 classes fail locally.
For the other 235,969 classes we have only the certified hexagon, and local failure is not claimed.

An earlier run first removed classes by exact lemmas (rotating a subset about the centre, angle cycles, a
triangle rule, slide and circle lemmas), which left 79,347 classes. The final proof does not use these lemmas:
every class has its own certificate or exact family.

## 4. What is computer-checked and what is not

This is a computer-assisted proof. It has no Lean formalisation. It rests on:

- the two enumerations, which agree on every count;
- floating-point rank decisions with a gap of about 10¹³ between kept and dropped pivots;
- the independent 40-digit Newton–Kantorovich checker, run on all 1,539,477 certificates, with the convexity
  margin argument of Section 3;
- the exact symbolic checks for the last 36 classes.

The checker and the search programs are in `code/`. The certificate file (certificates.txt.gz, 168 MB, sha256 6dd8826f9521eef8ba38a93ade1940127b3ac6c2d019572da14e8df225b7c372) is too large for the repository; it can be regenerated with find2.py, find3.py and find4.py, and the checker then rerun on it (see `code/README.md`).

## 5. Prior work

We searched GitHub issues, code and READMEs for the arXiv id, the authors and topic words; OpenAlex citers
(5 works, none about this question) and title search; Z. He's catalogue; MathNotSlop; 12fn; Toolbloxindex;
and isitsolved. We found no earlier answer.
