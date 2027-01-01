# For embedded 3VPs, the smallest realizable nonplanar skeleton has 14 vertices: Knuth's "Signed skeletons", Problem 5

**AI-assisted proof (Claude)**

## Main result

**Theorem.** Knuth's note *Signed skeletons* asks for the smallest nonplanar cubic graph that is the skeleton of a 3VP (Problem 5), and guesses 14 (the Heawood graph, realized by the Szilassi polyhedron).
- **Embedded 3VPs** (different faces meet only along shared edges and vertices): no nonplanar cubic graph on 12 or fewer vertices is the skeleton of a 3VP. The Szilassi polyhedron is an embedded 3VP with a nonplanar 14-vertex skeleton. So the answer is exactly **14**, as Knuth guessed (Theorem 3).
- **Knuth's definition as written** (faces flat and not self-intersecting, holes really interior, but nothing said outright about two different faces crossing): no nonplanar cubic graph on at most 8 vertices is a skeleton. That covers K₃,₃ = C3, on which Knuth bet (Theorem 1), and C5 and C7, which he believed unrealizable (Theorem 2(a)). Here 10 and 12 vertices stay open.

**Credit.** The 12-vertex step comes down to "an embedded polyhedral torus needs 7 faces", which others claimed first: fransys-code/math-theorems (six-faces/PROOF.md, 18 Dec 2026, a hand proof that every closed surface inside at most 6 planes is a sphere), kaoalllex/polyhedrons (five-and-six-faces.md, about 22 Dec 2026, the same oriented-matroid method we use) and ahnevskiy/szilassi (note 09, 27 Dec 2026). Szilassi (2008) states the 7-face minimum without proof. Our step 4 is an independent exact check of the case needed here. What is new is the application to Knuth's question. Details are under "Credit and related claims".

How the parts fit together:
- Theorem 1 (K₃,₃) is a short hand proof.
- Theorem 2 adds hand-proved geometric facts and a finite check of all face-cycle systems, for 8 and 10 vertices.
- Theorem 3 finishes 12 vertices: what remains after the finite check is 10 six-face torus systems, and an exact check over every generic arrangement of 6 planes rules them out.

## Source

D. E. Knuth, *Signed skeletons*, an unpublished note (https://cs.stanford.edu/~knuth/papers/signed-skeletons.pdf). It is dated 24 April 2020 and was revised on 5 August 2026, after GPT 5.4 improved it with Stappers and Rokicki in April–May 2026.

On C3 = K₃,₃, the smallest nonplanar cubic graph, the note says: "I'm willing to bet that C3 is unrealizable." It adds that six vertices aren't enough for a nonplanar skeleton, and that Knuth has no rigorous proof.

Definitions in the note:
- A *3VP* is a compact polyhedron with finitely many vertices. Each vertex lies on exactly three faces and on exactly three edges.
- Each face is a flat polygon, possibly with polygonal holes. "Those polygons must not be self-intersecting; the polygons that define interior holes must really be interior."
- Every edge belongs to exactly two polygons. Every edge is convex or concave, so adjacent faces are never coplanar.
- A signed cubic graph is *realizable* if it is the signature of some 3VP.

## Part 1: K₃,₃

**Theorem 1.** No 3VP has K₃,₃ as its skeleton. So no signature of C3 is realizable.

### Proof

Suppose P is a 3VP with skeleton K₃,₃: 6 vertices and 9 edges.

1. Take any face. Its boundary consists of the outer polygon and its holes. Each of these is a simple cycle of K₃,₃, because the polygons are not self-intersecting. The cycles are vertex-disjoint, because holes are really interior.
2. Every cycle of K₃,₃ alternates between the two sides, so it uses at least two vertices on each side. Two disjoint cycles would need four vertices on one side, but each side has only three. So every face is a polygon without holes, bounded by a single cycle of length 4 or 6.
3. Each edge lies in exactly two faces. So the face lengths add up to 2 × 9 = 18. Since 18 is not divisible by 4, some face is a hexagon.
4. A hexagonal face is a Hamiltonian cycle, so its plane contains all six vertices of P. Then every face lies in that plane, since each face's vertices are among those six points and include three that are not collinear.
5. So the two faces at any edge are coplanar. This contradicts the rule that every edge is convex or concave, which is part of being a signature. ∎

The proof does not need Euler's formula or orientability. Step 4 alone rules out every arrangement.

### Remarks

- This fits the known fact that a polyhedral torus needs at least seven vertices; the Császár torus attains seven. Combinatorially, K₃,₃ is the three-hexagon map on the torus.
- The note also believes that the 8-vertex nonplanar graphs C5 and C7 are unrealizable, and that the smallest realizable nonplanar graph has 14 vertices (Problem 5). Theorem 2(a) settles C5 and C7, and Theorem 3 settles Problem 5 for embedded 3VPs.

### Prior work searched (for Knuth's note)

GitHub code, issues and README search ("signed skeletons", "3VP", K3,3 with Szilassi). isitsolved/journal. The 12fn, MathNotSlop and Toolblox READMEs; 12fn has Grünbaum–Szilassi toroidal results but nothing on Knuth's note. No claim found.

## Part 2: every nonplanar cubic graph on 8 or 10 vertices

**Theorem 2.**
(a) Neither 8-vertex nonplanar cubic graph (C5 or C7 in Knuth's list) is the skeleton of any 3VP. This proves Knuth's belief that both are unrealizable, using only the note's definition.
(b) **Assume the 3VP's surface is embedded**: different faces meet only along shared edges and vertices. Under that assumption, no nonplanar cubic graph on 10 vertices is the skeleton of a 3VP. This covers all ten connected ones and K₃,₃ ∪ K₄. The note asks for a polyhedron that is "physically realizable", whose polygons "must not be self-intersecting" and whose holes "must really be interior". It does not say outright that different faces may not cross, so (b) states the assumption explicitly. Part (a) does not need it.

So, for embedded 3VPs, the smallest realizable nonplanar cubic graph has at least 12 vertices. Knuth believes the answer to his Problem 5 is 14.

### Geometric facts (proved by hand)

1. **Face structure.** At a vertex v with edges e₁, e₂, e₃, the three faces at v contain the three pairs {e₁e₂}, {e₂e₃}, {e₃e₁}. Each edge lies in two faces, and v lies on exactly three faces. So no face passes through v twice. Every boundary component of a face is therefore a simple cycle, and the components of one face are vertex-disjoint. The face cycles are fixed by one binary choice per edge: how the two face-corners at one end continue at the other end. That gives 2^E systems of cycles.
2. **The edges at a vertex are not coplanar.** Suppose e₁ and e₂ are collinear. If e₃ is off their line, the faces through {e₂e₃} and {e₃e₁} both contain that line and e₃, so they are coplanar; they share e₃, a contradiction. If e₃ is on the line too, it overlaps e₁ or e₂. So no two edges at a vertex are collinear. If the three edges are coplanar, each face at v contains two non-collinear edges in that plane, so all three faces are coplanar, a contradiction again.
3. **No chords.** If v lies on face F, the third neighbour of v is not in the plane of F, by fact 2.
4. **Coplanar closure.** Suppose a plane Π contains three consecutive vertices a, v, c of a face cycle C. By fact 2 these three points are not collinear, so C lies in Π. Start from Π = plane(F) for each face F and close under this rule. If some vertex then has all three neighbours in Π, fact 2 is contradicted.
5. **Collinear closure.** Two faces that share an edge lie in distinct planes, so all their common vertices lie on the line where the planes meet. Two such collinear sets that share two points lie on one line. If a vertex lies on one of these lines together with two of its neighbours, fact 2 is contradicted.
6. **Orientability** (used only in (b)). An embedded closed surface in ℝ³ is orientable. So the face cycles can be oriented so that each edge is traversed once in each direction.

The check uses each boundary cycle as a separate "face", each with its own plane. Facts 3–6 hold for boundary cycles, and grouping cycles into faces with holes only adds constraints. So a contradiction for the cycle system rules out every way of grouping them.

### Finite check (computer)

`scripts/check_faces.py` takes the cubic graphs from nauty's `geng -c -d3 -D3 n`. For every nonplanar graph it runs through all 2^E cycle systems and applies facts 1, 3, 4, 5 and optionally 6.
- n = 8: both graphs, 4,096 systems each. Every system fails using facts 1–5 alone.
- n = 10: ten graphs, 32,768 systems each, plus K₃,₃ ∪ K₄. With fact 6, every system fails. Without fact 6, five systems survive, in three graphs. All five are 6-face maps on the projective plane (χ = 1), and the rules do not exclude polyhedral immersions of them.
- Sanity check: on planar cubic graphs the same rules leave the true face structures, such as the tetrahedron and the prism, so the rules do not kill everything.
- n = 12: 53 nonplanar connected graphs, 262,144 systems each. Exactly 10 orientable systems survive, in 4 graphs; they are listed in `scripts/surv12.txt`. All are 6-face maps on the torus (12 − 18 + 6 = 0).

## Part 3: 12 vertices, and the answer 14 for embedded 3VPs

**Theorem 3.** Assume, as in Theorem 2(b), that the 3VP's surface is embedded. Then no nonplanar cubic graph on 12 or fewer vertices is the skeleton of a 3VP. The Szilassi polyhedron is an embedded 3VP whose skeleton is the Heawood graph (14 vertices, nonplanar). So for embedded 3VPs, the answer to Knuth's Problem 5 is exactly 14, as he guessed. Without the embedding assumption, 12 vertices stay open.

The proof has five steps. Steps 1 and 2 are by hand. Steps 3 and 4 are an exact computer check with rational arithmetic, with no floating point.

### Step 1: what is left after Part 2

Every cubic graph has an even number of vertices, and n ≤ 10 is done (Theorems 1 and 2).

*Connected graphs with 12 vertices.* The check in Part 2 leaves exactly 10 orientable cycle systems, in 4 of the 53 nonplanar graphs (`scripts/surv12.txt`). Each has 6 cycles, which makes it a 6-face map on the torus.

*Disconnected graphs with 12 vertices.* The components have 4, 6 or 8 vertices, so a nonplanar component is K₃,₃ or one of the two 8-vertex graphs. Each face boundary cycle lies inside one component. Facts 1–5 and the proof of Theorem 1 are statements about cycles: which cycles share edges, and which vertices are coplanar or collinear. So they apply to the cycles inside that component on their own, even if a face also has holes bounded by cycles from another component. Theorem 1 and the n = 8 check (which uses facts 1–5 only) therefore rule out the nonplanar component.

*Faces with holes.* Two boundary cycles of one face, or two different faces, can share a plane only if they share no edge. In 6 of the 10 systems, every two of the 6 cycles share an edge, so there are 6 distinct planes. In the other 4 systems exactly one pair of cycles shares no edge. For those, step 4 also tests the pair in one plane: once as two separate faces, and once as a single face with a hole.

### Step 2: we may assume the planes are in general position

Take an embedded example. Each vertex lies on exactly three faces, and their planes meet only in that vertex: by fact 2 the three edges at the vertex are not coplanar, so the three normals are independent. So the vertex is the unique solution of a 3×3 linear system, and it moves continuously when the planes move.

Fix a triangulation of every face, a polygon possibly with holes, using only its own vertices. Now move the face planes slightly, keeping two cycles of one face in a common plane. Each vertex stays on its three planes, so every face stays flat and every triangle stays nondegenerate. The triangulated surface was embedded, and embeddedness of a triangulated surface survives small motions of its vertices:
- Disjoint triangles are at positive distance, so they stay disjoint.
- Two triangles with a common edge in different planes meet only on the line of intersection of their planes. Each is convex, so each meets that line exactly in the common edge. Triangles in the same face stay a triangulation of a simple polygon.
- Two triangles with only a common vertex v meet in a convex set, and each meets the line of their planes in a ray from v or in v alone. Those rays point in opposite directions, or one of them is just v; otherwise the triangles would already share a segment. That stays true after a small motion.

Two different faces still lie in different planes, so every edge stays convex or concave. Every perturbation that is small enough therefore gives an embedded 3VP with the same skeleton and the same faces. Almost every perturbation puts the k distinct face planes (k = 6, or k = 5 in the case of a shared plane) together with the plane at infinity in general position: every 4 of these k + 1 planes, written as vectors in ℝ⁴, are linearly independent.

### Step 3: there are finitely many cases

Write the k planes and the plane at infinity as vectors in ℝ⁴. Every condition in step 4 only compares points that are triple intersections of the planes: their order along a line, and which side of a plane they lie on. With at most 6 face planes, any three such points in one face plane include two on a common line, so every one of these comparisons is a sign of a 4×4 determinant of the k + 1 vectors. So whether a face system is embedded depends only on the oriented matroid: the list of those signs.

For k = 6 this is a uniform oriented matroid of rank 4 on 7 elements. Its dual is a simple arrangement of 7 lines in the projective plane, and there are exactly 11 of those up to relabelling and reorientation, all realizable by straight lines (Goodman–Pollack). Random integer configurations reach 11 classes within 53 samples (`scripts/exact/classes.py`; the class of a sample is its sign vector minimised over all 7! relabellings and 2⁷ reorientations). `scripts/exact/arrangements11.json` stores one integer representative per class. Every labelled case comes from a representative by choosing which element becomes the plane at infinity and which plane goes to which face: 11 × 7 × 6! = 55,440 cases. A projective change of coordinates sends the chosen element to infinity; it keeps all incidences and orders, and it keeps the arithmetic rational. The k = 5 cases arise as 6 of the 7 elements in the same way.

### Step 4: the exact test

`scripts/exact/exact.py` places each vertex at the exact rational meeting point of its three face planes. It accepts the system only if all of these hold:
- the vertices are distinct;
- each face cycle is a simple polygon in its plane, with no back-tracking at a vertex;
- the boundary cycles of a face with a hole are disjoint, and exactly one of them contains the others;
- for every two faces, their closed regions meet only in their common edges. The test computes where the two regions cross the line where their planes meet. All break points are exact, so testing the break points and the midpoints between them settles the question. This also catches an edge that pierces another face.
- two separate faces in the same plane are disjoint.

Results (`scripts/exact/runall.py`, output in `scripts/exact/runall.out`, 2.5 minutes):
- All 10 torus systems, 6 planes: 0 embedded out of 55,440 cases each.
- The 4 systems with a non-adjacent pair, 5 planes: 0 out of 55,440, both as two separate coplanar faces and as one face with a hole.

### Step 5: checking the test

- The cube is found in 6,768 of its 55,440 labelled cases, the triangular prism in 22,176 of 55,440, and the tetrahedron in all 27,720 (`scripts/exact/sane2.py`, `sane3.py`). Any 4 generic planes bound a tetrahedron, so that count must be all of them.
- The 5 non-orientable systems on 10 vertices (`scripts/surv10n.txt`), which cannot be embedded, are found in 0 of 55,440 cases each.
- Szilassi polyhedron: coordinates from a public mesh file (`szilassi.obj` from github.com/ddiakopoulos/polymer, not copied here; download it into `scripts/exact/` to rerun `szil.py`). Grouping its 28 triangles into 7 hexagons gives exactly flat faces. The vertices are exactly the triple points of the face planes, the skeleton is cubic with 14 vertices and 21 edges and is nonplanar, every two faces share an edge, and the same test accepts it as embedded (`scripts/exact/szil.py`). The 7 planes are distinct, so every edge is convex or concave, and each hexagon is a simple polygon. So it meets the note's definition of a 3VP.

An earlier floating-point search (300,000 random arrangements plus annealing, `scripts/geo3.py`, `scripts/hill2.py`) also found nothing.

### Credit and related claims

The 12-vertex step is a special case of earlier claims that a polyhedral torus needs 7 faces. Found after the computation, by following links from github.com/ahnevskiy/szilassi (docs/en/09-torus.md):
- **fransys-code/math-theorems, six-faces/PROOF.md (18 December 2026), hand proof.** Its Theorem A says that a closed surface embedded in ℝ³ and contained in the union of at most 6 planes is a sphere. Its Corollary B says that an embedded polyhedral surface that is not a sphere needs 7 distinct face planes. Here the 6 cycles of a 12-vertex system lie in at most 6 planes. Theorem A would make the surface a sphere, and then the skeleton, drawn on the sphere, would be planar. So Theorem A alone would give step 4. We have not checked that proof.
- **kaoalllex/polyhedrons, proofs/five-and-six-faces.md (about 22 December 2026).** It shows that 5 or 6 pairwise adjacent trivalent faces cannot form an embedded surface. It uses the same reduction as steps 2–3: general position, 11 types of 7 planes, each plane sent to infinity in turn. It is checked by an AI review.
- **ahnevskiy/szilassi, note 09 (27 December 2026).** It rules out six-face tori by two enumerations.
- Older sources: Szilassi (Bridges 2008) states "In the class {6, 3} the minimal number of faces is 7" without proof. The fransys README cites Stewart (1980), Szilassi (1983, 1986) and Grünbaum (1999); we have not read these.

So the fact that a torus needs 7 faces was already claimed. Our step 4 is an independent exact check of the special case needed here. What we add is the application to Knuth's note: Part 2's reduction of every nonplanar cubic graph on at most 12 vertices to these 6-face tori, the disconnected and holed cases, and the conclusion that the answer to Problem 5 for embedded 3VPs is 14. A search for "signed skeletons" and "3VP" in GitHub code, issues and READMEs found no claim on Knuth's note itself.

Side check: the same cycle-system enumeration, with orientability, finds no 6-face torus system on any of the 32 planar 12-vertex cubic graphs, and no system of n/2 cycles for n = 6, 8, 10 (`scripts/exact/tor*.py`). For simple tori with disc faces, this agrees with the 7-face bound claimed above.
