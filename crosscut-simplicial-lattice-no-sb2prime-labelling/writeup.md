# Generalized SB-labellings: a crosscut-simplicial lattice with none, and meet-semidistributive lattices always have one

**AI-assisted proof (Claude)**

## Question

T. McConville, *Crosscut-simplicial lattices*, Order 34 (2017), arXiv:1409.6269, Section 2. Besides the Hersh–Mészáros SB-labellings (SB1)+(SB2) he defines a weaker labelling:

- (SB1) if y ≠ z both cover x, then λ(x⋖y) ≠ λ(x⋖z);
- (SB2′) if B is a subset of the atoms A of (x, 1̂), then every saturated chain from x to ⋁B contains each label λ(x⋖y), y ∈ B, at least once, and no label λ(x⋖z), z ∈ A − B.

He proves that such lattices are crosscut-simplicial (for every interval [x, y], y is not the join of a proper subset of the atoms of [x, y]) and writes: "We do not know of a crosscut-simplicial lattice that does not admit this more general version of SB-labelling."

## Result

**Theorem.** The 10-element lattice L with covers

0̂ ⋖ a, b, c;  a ⋖ p, r;  b ⋖ p, q;  c ⋖ d, e;  e ⋖ r, q;  p, q, r, d ⋖ 1̂

is crosscut-simplicial and has no labelling satisfying (SB1) and (SB2′).

Joins used: a∨b = p, a∨c = r, b∨c = q, a∨b∨c = 1̂, d∨e = 1̂.

An exhaustive computer search (all lattices up to 11 elements, nauty `genposetg` plus a SAT solver) shows (not in Lean) that L is the smallest example and the only one with 10 elements; there are 10 more with 11 elements.

**Theorem 2.** Every finite meet-semidistributive lattice has a labelling satisfying (SB1) and (SB2′): label the cover x ⋖ y by m(x, y), the largest m with m ∧ y = x.

McConville's abstract says of meet-semidistributive lattices "we do not know whether all such lattices admit an SB-labelling". Our earlier result 208 ([semidistributive-trim-lattice-no-sb-labelling](../semidistributive-trim-lattice-no-sb-labelling)) showed that for the original (SB2) the answer is no. Theorem 2 shows that for McConville's own relaxation (SB2′) the answer is yes. Together: meet-semidistributive lattices always have an (SB2′) labelling but may have no (SB2) labelling, and crosscut-simplicial lattices in general may have neither. Theorem 2 also gives a labelling proof of McConville's theorem that meet-semidistributive lattices are crosscut-simplicial.

The labelling itself is standard. In a semidistributive lattice m(x, y) is κ(j), where j is the join-irreducible label of the cover (Barnard's canonical join complex and the κ map in the theory of semidistributive lattices). What we have not found anywhere is the statement that it satisfies (SB2′).

## Proof

*Crosscut-simplicial.* The intervals with at least two atoms are [0̂,1̂] (atoms a, b, c; pairs join to p, r, q, all below 1̂), [0̂,p], [0̂,q], [0̂,r], [a,1̂], [b,1̂], [c,1̂], [e,1̂] (two atoms each, neither equal to the top). In an interval with one atom the only proper subset is empty, whose join is the bottom. (Also checked by machine, and in Lean.)

*No labelling.* Suppose λ satisfies (SB1) and (SB2′). Write A, B, C for the labels of 0̂⋖a, 0̂⋖b, 0̂⋖c; by (SB1) they are distinct.

1. x = 0̂, set {a, c}, join r: the chain 0̂⋖c⋖e⋖r contains no label of 0̂⋖b, so λ(c⋖e) ≠ B.
2. x = 0̂, set {b, c}, join q: the chain 0̂⋖c⋖e⋖q contains no label of 0̂⋖a, so λ(c⋖e) ≠ A.
3. x = 0̂, set {a, b, c}, join 1̂: the chain 0̂⋖c⋖d⋖1̂ contains A and B. Its first label is C, so A and B are among λ(c⋖d), λ(d⋖1̂).
4. x = c, set {d, e}, join 1̂: the chain c⋖d⋖1̂ contains λ(c⋖e). By (SB1) at c, λ(c⋖e) ≠ λ(c⋖d), so λ(c⋖e) = λ(d⋖1̂).

By 1, 2 and 4, λ(d⋖1̂) is neither A nor B. By 3, A and B are then both equal to λ(c⋖d), contradicting A ≠ B. ∎

## Proof of Theorem 2

For a cover x ⋖ y the set {m : m ∧ y = x} contains x and is closed under joins by meet-semidistributivity, so it has a largest element m(x, y). Then m(x, y) ∧ y = x, and m ∧ y = x implies m ≤ m(x, y).

*Fact.* If y ≠ z both cover x, then z ∧ y = x. (It lies in [x, y]; if it were y then y ≤ z and so y = z.)

*(SB1).* If m(x, y) = m(x, z) = m with y ≠ z, the Fact gives z ≤ m(x, y) = m, so m ∧ z = z ≠ x. Contradiction.

*(SB2′), labels that must not appear.* Let z ∉ B be a cover of x. By the Fact every y ∈ B is ≤ m(x, z), and so is x, so ⋁B ≤ m(x, z). For an edge u ⋖ v of the chain, v ≤ m(x, z), so m(x, z) ∧ v = v ≠ u, and the label m(u, v) is not m(x, z).

*(SB2′), labels that must appear.* Let y ∈ B. The chain starts at x (not ≥ y) and ends at ⋁B (≥ y), so some edge u ⋖ v has y ≰ u and y ≤ v. Since x ≤ u, we get u ∧ y = x, so u ≤ m(x, y). Also v ≰ m(x, y), so m(x, y) ∧ v = u and m(x, y) ≤ m(u, v). Conversely, m(u, v) ∧ v = u and y ≤ v, so y ≰ m(u, v). Since m(u, v) ≥ u ≥ x, this gives m(u, v) ∧ y = x, so m(u, v) ≤ m(x, y). Hence m(u, v) = m(x, y). ∎

Also checked by machine on every meet-semidistributive lattice with up to 11 elements (`code/kap.py`).

## Lean

`lean/CrosscutSB2.lean` (Lean 4 + Mathlib). General definitions: `CrosscutSimplicial` for any finite lattice (y is not x ⊔ ⋁S for a proper subset S of the atoms of [x, y]), and `IsSB2Labelling` for any lattice with a bottom and any label type, with saturated chains as lists of covers. Main theorem `CrosscutSB.answer : CrosscutSimplicial L ∧ ∀ lab, ¬ IsSB2Labelling lab`. The order, joins and meets of L are given by tables and checked with `decide`; the cover list is checked against `CovBy`. The no-labelling part follows the four steps above. Theorem 2 is `CrosscutSB.exists_SB2_labelling`, for any finite lattice with a bottom satisfying the meet-semidistributive law (a ∧ c = b ∧ c ⇒ (a ∨ b) ∧ c = a ∧ c), with the labelling `mlab` defined as above. Axioms: propext, Classical.choice, Quot.sound only (no `native_decide`).

## Checks

- `code/check.py`: independent check (lattice axioms, covers, crosscut-simplicial, exhaustive labelling search with pruning: no labelling).
- The exhaustive search over lattices (input from nauty's `genposetg`; lattice counts agree with OEIS A006966 up to 12 elements) is a computer search, not in Lean; its scripts are not included.

## Earlier claims

We found no earlier answer (search of 1 January 2027): OpenAlex title search and the 14 citers of McConville's paper; GitHub code, README and issue searches ("crosscut-simplicial", "SB-labelling"), isitsolved/journal, blakestone-x/math; Z. He's preprint index; web search. For Theorem 2: the arXiv sources of the 12 citers on arXiv and of arXiv 2209.11734, 2410.06182 and 2009.02389 were searched for "SB2", "SB-label" and "crosscut"; none states (SB2′) for meet-semidistributive lattices. Not read: the Order journal version of McConville's paper (arXiv text used), and the two theses among the citers (McConville, "Biclosed sets in combinatorics", 2015; Barnard, "The canonical join representation in algebraic combinatorics", 2017), either of which could state Theorem 2.
