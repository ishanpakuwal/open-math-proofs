# A semidistributive, trim lattice with no SB-labelling

**AI-assisted proof (Claude)**

## The question

Hersh and Mészáros (*SB-labelings and posets with each interval homotopy equivalent to a sphere or a ball*, arXiv:1407.5311, J. Combin. Theory Ser. A 2017) introduced SB-labellings of finite lattices. A lattice with an SB-labelling has every open interval homotopy equivalent to a ball or a sphere. In particular its Möbius function takes only the values −1, 0, 1.

Two papers then asked whether the natural classes of lattices with this Möbius property always have an SB-labelling:

- **McConville**, *Crosscut-simplicial lattices* (arXiv:1409.6269, Order 2017). The abstract says: "we prove that every meet-semidistributive lattice is crosscut-simplicial, though we do not know whether all such lattices admit an SB-labelling."
- **Mühle**, *SB-labelings, distributivity, and Bruhat order on sortable elements* (arXiv:1407.7507, Electron. J. Combin. 22, 2015), Remark 3.4: "it would be interesting whether [semidistributive] lattices are always SB-lattices", and "again it would be interesting to know whether trim lattices are always SB-lattices".

## Result

**Theorem.** There is an 11-element lattice L that is meet-semidistributive, join-semidistributive and trim, and has no SB-labelling.

So the answer to all three questions is **no**. This is a small result. The example is a one-element change of an example McConville gives himself (next paragraph).

**Credit.** The example is almost in McConville's paper. His Figure 3 (tikz label `fig_sb_labelling`, "A lattice with an edge-labelling satisfying (SB1) and (SB2′)") is a 10-element lattice: a cube B₃ on a new bottom element, plus an extra atom that is covered directly by the top of the cube. We checked this reading against the tikz source of arXiv:1409.6269. He uses that lattice to show that a crosscut-simplicial lattice can lack an SB-labelling. Later in the paper he notes that it is not meet-semidistributive. The obstruction used below (three upper covers inside an interval that allows only two labels) already applies to his example. Our lattice is his with one new top element placed above both the cube and the extra atom. That one element restores meet- and join-semidistributivity and makes the lattice trim. What is new here is that extra element, the check that the result is semidistributive and trim, and the answer to the three questions.

### The lattice

L is the family of subsets

∅, {0}, {4}, {1,4}, {2,4}, {3,4}, {1,2,4}, {1,3,4}, {2,3,4}, {1,2,3,4}, {0,1,2,3,4}

of {0,…,4}, ordered by inclusion. This family is closed under intersection, so it is a lattice. In words: take a Boolean lattice B₃ (from {4} up to {1,2,3,4}). Put a new bottom 0̂ under it and a new top 1̂ over it. Then add one more atom a = {0}, which is covered by 1̂. (With a 2-element chain in place of B₃, this construction gives the pentagon N₅.)

### Why there is no SB-labelling

Recall the definition (Hersh–Mészáros, Definition 3.4, the "index 2 formulation"). Take any u that is covered by two different elements v and w. Then:

(i) the edges u ⋖ v and u ⋖ w get different labels;
(ii) every saturated chain from u to v ∨ w uses both of these labels;
(iii) no such chain uses any other label.

McConville's version (SB1) and (SB2) implies (i)–(iii), so the argument below rules out both versions.

**Lemma.** Suppose a lattice has an SB-labelling, u ⋖ v, u ⋖ w and v ≠ w. Then every element of the interval [u, v∨w] has at most two upper covers inside that interval.

*Proof.* Every cover relation x ⋖ y inside [u, v∨w] lies on some saturated chain from u to v∨w. So by (iii) its label is λ(u,v) or λ(u,w). If x had three upper covers in the interval, the three edges leaving x would carry only two labels between them. That contradicts (i) applied at x. ∎

In L, take u = 0̂, v = {0} and w = {4}. Then v ∨ w = 1̂, so the interval is all of L. But {4} has three upper covers {1,4}, {2,4}, {3,4}. So L has no SB-labelling. ∎

### L is semidistributive and trim

- **Meet-semidistributive:** x∧y = x∧z implies x∧(y∨z) = x∧y. **Join-semidistributive:** the dual. Both are checked over all 11³ triples. By hand: every nonzero element of B₃ meets a in 0̂, and every element other than 0̂ and a joins with a to 1̂. Inside B₃ ∪ {0̂, 1̂} both laws hold because B₃ is distributive.
- **Trim** (Thomas): L is extremal and left modular.
  - It has 5 join-irreducibles ({0}, {4}, {1,4}, {2,4}, {3,4}) and 5 meet-irreducibles ({0}, {1,2,4}, {1,3,4}, {2,3,4}, {1,2,3,4}).
  - Its length is 5. The chain ∅ ⋖ {4} ⋖ {1,4} ⋖ {1,2,4} ⋖ {1,2,3,4} ⋖ 1̂ has length 5, and the height function (0, 2, 1, 2, 2, 2, 3, 3, 3, 4, 5) shows no chain is longer.
  - Every element of that chain is left modular: (y ∨ x) ∧ z = y ∨ (x ∧ z) for all y ≤ z.
- L is not distributive.
- As McConville's theorem predicts, L is crosscut-simplicial and its Möbius function takes only the values −1, 0, 1 ([scripts/verify.py](scripts/verify.py)).

## Remarks

- The obstruction is local and simple. The Lemma gives a quick necessary condition for SB-labellings that may be useful elsewhere: inside every interval [u, v∨w] with u ⋖ v, w, the cover graph has upward out-degree at most 2.
- L does have a labelling satisfying McConville's weaker condition (SB2′). It extends the labelling in McConville's figure. This condition asks that every chain from x to ⋁B uses each label of B and no label of an atom outside B; other labels are allowed. Label 0̂ ⋖ a by A, 0̂ ⋖ {4} by B, a ⋖ 1̂ by B, {1,2,3,4} ⋖ 1̂ by A, and the edges of B₃ by their coordinate 1, 2 or 3 (checked by [scripts/sb2p.py](scripts/sb2p.py)). So L says nothing about McConville's other question: is there a crosscut-simplicial lattice with no (SB1)+(SB2′) labelling?
- Natural special classes are known to be SB-lattices: distributive and join-distributive lattices, weak orders, Tamari lattices, s-weak orders, and framing lattices (arXiv:2612.45605, December 2026). L shows that semidistributivity, or trimness, is not enough on its own.
- A random search over intersection-closed families ([scripts/small.py](scripts/small.py), SAT check [scripts/sat.py](scripts/sat.py)) found no meet-semidistributive lattice with fewer than 11 elements that has no SB-labelling. That search was not exhaustive, so minimality is not claimed.

## What is checked, and how

**Lean 4 + Mathlib** ([lean/SBCounter.lean](lean/SBCounter.lean), 216 lines, sha256 c1511905cfa497e6b7911c395f70546402faad5e17be5afe1d2f3cf99f924642). `#print axioms SBCounter.answer` gives [propext, Classical.choice, Quot.sound]: no sorry, no native\_decide.

- `L` is `Fin 11` with a Mathlib `Lattice` instance. The order is inclusion of bitmasks, and `le_iff_subset` states that the order is inclusion of the listed subsets.
- `IsSBLabelling` is Hersh–Mészáros Definition 3.4 word for word, with saturated chains as lists that are chains for Mathlib's `CovBy`. Labels may take values in any type.
- Headline `SBCounter.answer`: `MeetSemidistributive L`, `JoinSemidistributive L`, 5 join-irreducibles, 5 meet-irreducibles, every strictly increasing list has at most 6 elements, an explicit maximal chain of 6 elements from bottom to top made of covers and left-modular elements, and `∀ lab, ¬ IsSBLabelling lab`.
- Also proved: `not_distrib`.

**Computations** (scripts/; run with `python3 -I`):

- [verify.py](scripts/verify.py): independent check of semidistributivity, trimness, the crosscut-simplicial property and the Möbius values.
- [sat.py](scripts/sat.py): SAT encoding of the index-2 conditions. It is UNSAT for L, using as many labels as there are edges.
- [chk.py](scripts/chk.py) and [small.py](scripts/small.py): the random search.
- [sb2p.py](scripts/sb2p.py): checks the (SB1)+(SB2′) labelling in the Remarks.

## Earlier work and claims search (30 Dec 2026)

- **McConville's own figure** (arXiv:1409.6269, Figure 3) is the same lattice without the new top element. It is crosscut-simplicial but not meet-semidistributive, and has no SB-labelling, by the same obstruction. We add one element. See "Credit" above.

- **OpenAlex citing papers.** All 14 citers of McConville, all 12 citers of Hersh–Mészáros and all 5 citers of Mühle were listed. Those with arXiv versions were downloaded and text-searched for "semidistributive", "trim" and "SB-label": Barnard 1610.05137, Defant–Williams 2111.08122, 2609.20656, 1808.05670, 2507.13214, 2612.43465, 1504.05213, 1708.02104, 1802.04342, 1411.3022, Lacina 2009.02389, 2612.45605, 1803.03151, 2108.13145, 1804.02761, 1910.13244. None addresses the question. Not read: Barnard's thesis (NC State, 2017), McConville's thesis (Minnesota, 2015), and the journal versions of McConville (Order 2017) and Hersh–Mészáros (JCTA 2017).
- **Latest versions.** McConville's arXiv paper still has only v1 with the question. The journal version was not read.
- **Claim trackers.** No hits in GitHub issue searches (arXiv ids, "SB-labeling", "semidistributive", "crosscut simplicial"), in README and code searches, in indexes of AI-written preprints and results, or in DataCite (Zenodo).
