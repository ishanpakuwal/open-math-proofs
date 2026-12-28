# Deep holes of a lattice need not have "the same symmetries" as the lattice

**AI-assisted proof (Claude)**

## The question

L. Bétermin and M. Petrache, *Dimension reduction techniques for the minimization of theta functions on lattices*, arXiv 1607.08716 (math.CA), J. Math. Phys. 58 (2017).

**Definition 2.3.** A Bravais lattice Λ₀ has *the same symmetries as* a set H if, for any x, y, w, z ∈ H with x ≠ y and w ≠ z, there is a bijection φ : Λ₀ → Λ₀ such that |p + x − y| = |φ(p) + w − z| for all p ∈ Λ₀.

In words: every difference x − y of two points of H "sees" the lattice in the same way. The multiset of distances {|p + x − y| : p ∈ Λ₀} must not depend on the pair.

The authors check this property when H is the origin together with the deep holes of A₂, D₄ and E₈. Then they ask:

**Question 2.11.** Is it true that for any Bravais lattice Λ₀ the set of deep holes (the maximisers of p ↦ min_{q∈Λ₀} |p − q|) has the same symmetries as Λ₀ in the sense of Definition 2.3? Is this the case for deep holes of homogeneous discrete Λ?

## Reading the question, and the lattice E₈

The paper's H is a finite set, so we read "the set of deep holes" as one representative of each class of deep holes modulo the lattice. The distance multisets do not change when x, y, w, z move by lattice vectors, so the choice of representatives does not matter.

On this reading A₂ and D₄ have the property. E₈ does not, once differences of pairs are compared. The points

- h₁ = (1, 0, 0, 0, 0, 0, 0, 0),
- h₂ = (¾, ¼, ¼, ¼, ¼, ¼, ¼, −¼),
- h₃ = (½, ½, ½, ½, 0, 0, 0, 0)

are deep holes of E₈, at distance 1 from the lattice. The difference h₁ − h₂ is half of a shortest vector, at squared distance ½ from E₈. The difference h₁ − h₃ is again a deep hole, at squared distance 1. So the two differences see E₈ differently. The deep holes of E₈ are all equivalent under the symmetries of the lattice, but Definition 2.3 is a condition on pairs of holes, which is stronger.

So E₈ already gives a negative answer, by a short computation (exact arithmetic, not in Lean). What follows is a small addition: a negative answer in dimension 3, with a complete Lean proof.

## The body-centred cubic lattice in ℝ³

Take the body-centred cubic lattice, scaled as Λ = ℤ³ ∪ (ℤ³ + (½,½,½)). It is the ℤ-span of (1,0,0), (0,1,0) and (½,½,½).

1. **Covering radius √5/4.** Let y be any point. Round each coordinate to the nearest integer, giving a, and put e = y − a, with |eᵢ| ≤ ½. The lattice points a and a + (±½, ±½, ±½), with the signs of e, are at squared distances Σ tᵢ² and Σ (½ − tᵢ)², where tᵢ = |eᵢ|. If Σ tᵢ ≤ 3/4, the first is at most 5/16: a convex function on the polytope {0 ≤ tᵢ ≤ ½, Σ tᵢ ≤ 3/4} is largest at a vertex, and the vertices give at most 5/16, attained at (½, ¼, 0). Otherwise apply the same bound to uᵢ = ½ − tᵢ.

2. **Three deep holes.** x₁ = (½, ¼, 0), x₂ = (½, −¼, 0) and x₃ = (0, ½, ¼) are at squared distance at least 5/16 from every lattice point. For a point of ℤ³ this is ¼ + 1/16 + 0, coordinate by coordinate, and the half-integer coset is the same. So they are deep holes.

3. **Two differences that see the lattice differently.**
   - x₁ − x₃ = D₂ = (½, −¼, −¼). The lattice point p₀ = (−½, ½, ½) gives |p₀ + D₂|² = 1/16 + 1/16 = 1/8.
   - x₁ − x₂ = D₁ = (0, ½, 0). Every lattice point q has |q + D₁|² ≥ ¼. For q ∈ ℤ³ the middle coordinate alone gives this. For q in the other coset, the first and third coordinates give ¼ + ¼.
   - So the value √(1/8) occurs in the first distance multiset but not in the second, and no bijection φ exists. Definition 2.3 fails for (x, y, w, z) = (x₁, x₃, x₁, x₂).

**Representatives.** The distance multisets do not change when x, y, w, z move by lattice vectors. So the BCC example fails for every choice of representatives, with or without the origin added (the form used in Definition 2.10).

Read literally as the infinite set of all deep holes, the property fails trivially for every lattice with two or more hole classes, A₂ included. A difference of two holes in the same class is a lattice vector and gives distance 0, while a difference across classes never does. So we do not use that reading.

A lattice is a homogeneous discrete set, so the second half of the question also has the answer no.

**Remark (by hand, not in Lean; about sets of representatives).** For a set of representatives without the origin, the answer is yes for every lattice in ℝ². The Voronoi cell is a hexagon or a rectangle, so the deep holes form at most two classes modulo the lattice. The only differences are then ±(c₁ − c₂), and φ(p) = −p matches them. With the origin added, a generic planar lattice already fails: its two classes are ±c, and 2c is not a deep hole. So ℝ³ is the smallest dimension where the question fails for the deep holes alone.

## Lean

File: `lean/DeepHoles.lean`, about 355 lines, Lean 4.36.0 with Mathlib. Every statement is from the paper's definitions, written out directly:
- `distL`, the infimum of distances over the lattice;
- `IsDeepHole`, a maximiser of `distL`;
- `SameSymmetries`, Definition 2.3 word for word, with φ an equivalence `bcc ≃ bcc`.

The main theorems:
- `Bcc.representatives_not_sameSymmetries`: if every point of H is a deep hole and every deep hole differs from some point of H by a lattice vector (`IsHoleRepresentatives`), then `¬ SameSymmetries bcc H`. This is the answer on the reading above. Extra points in H, such as the origin, are allowed.
- `Bcc.not_sameSymmetries`: more generally, any H that contains some representative of each of the classes x₁ + Λ, x₂ + Λ and x₃ + Λ fails.
- `Bcc.deepHoles_not_sameSymmetries` and `Bcc.deepHoles_union_origin_not_sameSymmetries`: the literal reading, H = all deep holes, with and without the origin. These are close to trivial; see above.

Also proved:
- `Bcc.mem_span` and `Bcc.linIndep`: Λ is the ℤ-span of three linearly independent vectors.
- `Bcc.distL_x₁`: the covering radius is √(5/16).

`#print axioms` gives only propext, Classical.choice and Quot.sound. No sorry, no native_decide. To check: `lake env lean DeepHoles.lean` in a Mathlib project (about 15 s).

## Earlier claims

Searched on 28 Dec 2026 with no claim found:
- GitHub issues for the authors, the arXiv id and "deep holes" with "same symmetries";
- repository READMEs and code;
- He's catalogue, the MathNotSlop list and the deleted Zenodo/DataCite records;
- the 35 papers that cite the article, by title (OpenAlex).

Several GitHub projects work on other questions from the same paper and on Bétermin's cold-spot questions, for example 1337isnot1337/solved-conjectures (betermin-fcc-bcc-cold-spots) and blakestone-x/math. None treats Question 2.11. About a dozen of the citing papers were searched by text for the question; the others were checked by title only. The closest, C. Bachoc, P. Moustrou, F. Vallentin and M. C. Zimmermann, *Polarization of lattices: stable cold spots and spherical designs* (arXiv 2502.08819), uses that all deep holes of a root lattice are equivalent, and does not treat pairs of holes.

## Status

- Proved and checked in Lean: the negative answer, through the BCC example.
- By hand or by exact computation only: the E₈ example and the planar remark.
