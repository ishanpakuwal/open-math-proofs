# Regions of the φ^p global Schwinger formula and non-crossing (p−2)-chord diagrams

**AI-assisted proof (Claude)**

## The question

Cachazo and Giménez Umbert, *Connecting scalar amplitudes using the positive tropical Grassmannian*, [arXiv:2205.02722](https://arxiv.org/abs/2205.02722) (2022), write the φ^p amplitude as an integral over x ∈ R^{n−3} whose support is the zero set of a piecewise linear function

  H(x) = Σ\_{1 ≤ a < b ≤ n, (p−2) ∤ (b−a)} f\_{[a,b]}(x),  (eq. 7.4)

where f\_{[a,b]} = Δ\_{a,b} − Δ\_{a,b+1} − Δ\_{a−1,b} + Δ\_{a−1,b+1} (eq. 2.15) and Δ\_{a,b} = min(x\_{a−2}, …, x\_{b−3}) for 2 ≤ a ≤ b−1, 4 ≤ b ≤ n, and 0 otherwise, with x\_0 := 0 (eq. 2.8).

Their **Conjecture 7.3** says that the regions are in bijection with the non-crossing (p−2)-chord diagrams on the points 0, …, n−3 (Definition 7.2), that the region of a diagram is given by

- x equal on the points of each chord, and
- x on a chord strictly smaller than x on any chord that it surrounds,

that these regions are all the solutions of H(x) = 0, and that the sum of their contributions produces all the φ^p trees.

Giménez Umbert and Yeats, [arXiv:2403.17051](https://arxiv.org/abs/2403.17051) (2024), proved the case p = 4 (their Conjecture 2.2, Section 2.4). In Section 5.1 they conjectured a closed form for general p,

  H^{φ^p}(x) = Σ\_{a=0}^{n−3} x\_a − Σ\_X min(x\_a, …, x\_b) + 2 Σ\_Y min(x\_a, …, x\_b),

with X the pairs a < b with b − a ∈ {1, p−3, p−1, 2p−5, 2p−3, …} and Y the pairs with b − a ≡ 0 mod p − 2, and that its zeros give the regions. They wrote that similar methods "would hope" to prove Conjecture 7.3 for general p.

## The result

Let p ≥ 3 and n ≥ 2 with (p − 2) dividing n − 2, and write k = p − 2.

1. **Zero set.** H(x) = 0 if and only if x lies in the region of some non-crossing k-chord diagram.
2. **Bijection.** A point lies in the region of at most one diagram, and every region is nonempty. So the regions are in bijection with the diagrams.
3. **The closed form.** For p ≥ 5, H^{φ^p} = H identically. Hence the Giménez Umbert–Yeats conjecture holds for every p ≥ 5. (For p = 4 the set X must be counted with multiplicity, because b − a = 1 is both "1" and "p − 3"; then H^{φ^4} is their eq. (1.9), which they proved.)

This settles the region part of Conjecture 7.3 for every p. **Not proved here:** the last clause, that the sum of the region contributions produces all the φ^p trees.

*On the last clause.* The "contribution" of a region is the integral of exp(−Σ\_{K\_p} t f) against the part of the distribution Q(x) of eq. (7.3) that lives on that region. Proving that these contributions add up to all FC(p−1, 1) trees needs two things that this work does not supply: the weight that the limit in (7.3) puts on each region (which depends on how H grows in the directions transverse to the region), and the evaluation of each region's integral as a sum over trees. Even for p = 4 the second step rests on the meadow and triangulation rule of Cachazo–Giménez Umbert (Section 6.2), with Giménez Umbert and Yeats proving the combinatorial bijection between triangulated extended diagrams and φ^4 trees (their Theorem 2.4). For general p they list the analogue as open, because the (p−2)-chords and the 2-chords interact (their Section 5).

A small remark on the text before the conjecture: it says the regions have dimension n/(p−2) − 1. The region of a diagram with m = (n−2)/(p−2) chords has one free value per chord, except the chord through point 0, where x\_0 = 0. So its dimension is (n−2)/(p−2) − 1 (for n = 10, p = 6, the formula n/(p−2) − 1 is not an integer). This follows at once from the description of the region; the Lean file does not state it as a dimension.

## How it is proved

Call the points 0, …, N−1 with N = n − 2. For an interval I = [i, j] of points let A = min\_I x, and let B = x\_{i−1} and C = x\_{j+1} be its neighbours, where they exist.

**Step 1 (each term).** With i = a − 2 and j = b − 3, the term f\_{[a,b]} equals A − min(A, B) − min(A, C) + min(A, B, C) (the identity behind eq. 2.13 of Cachazo–Giménez Umbert), where a missing neighbour drops out. This is max(0, A − max(B, C)), and max(0, A − B) or max(0, A − C) at the ends. The whole interval would give just A, but its length N is divisible by k, so it is not in the sum. So every term is nonnegative, and it vanishes unless the interval is \*isolated\*: all its values exceed every neighbour. The length of [a−2, b−3] is b − a. Therefore

  H(x) = 0 ⟺ every isolated interval has length divisible by k.  (P)

**Step 2 (regions satisfy P).** Let x be in the region of a diagram D, and let I be isolated. If a chord met I and also had a point outside, the neighbour of I on that side would either belong to the chord (equal value, not smaller) or lie strictly inside the chord, hence on a surrounded chord (larger value). Both contradict isolation. So I is a union of whole chords, and its length is a multiple of k.

**Step 3 (P gives a diagram).** Take a point i with value v. Its \*component\* is the largest interval around i on which x ≥ v. The component is isolated (or is everything), so its length is divisible by k. Inside it, the points with value larger than v form maximal runs, each isolated, so their total is divisible by k too (induction from left to right). Hence the number of points of value v in the component is divisible by k. Group those points, read from left to right, into consecutive blocks of k. These blocks, over all components, form a partition into blocks of size k. Two blocks cannot cross: if a < b < c < d with a, c in one block and b, d in another, comparing values along the two components forces equal values and the same component, and then the grouping puts b with a. Equal values on a block are built in, and a point strictly inside a block has value ≥ v, with equality only if it is in the same group, so surrounded chords have larger values.

**Step 4 (uniqueness).** If x is in the region of a diagram D, then every chord of D is exactly one of the groups of Step 3. The points of value v in the component to the left of a chord's first point are a union of whole chords, so their number is divisible by k, and the chord's own points are the next k points of value v. So D is determined by x.

**Step 5 (nonempty).** Give each point the number of chords that surround its chord. This point lies in the region.

**Step 6 (the closed form).** Collecting the coefficient of min over an interval of length ℓ in H gives χ(ℓ) − 2χ(ℓ−1) + χ(ℓ−2), with χ(ℓ) = 1 if k ∤ ℓ and 0 otherwise, and the last two terms present only when ℓ ≥ 2 and ℓ ≥ 3. For k ≥ 3 this is 1 for ℓ = 1, and −[k | ℓ] + 2[k | ℓ−1] − [k | ℓ−2] for ℓ ≥ 2, which are exactly the coefficients of H^{φ^p}.

## Lean

[PhiP.lean](PhiP.lean), 1,179 lines, Lean 4.36.0 with Mathlib. It compiles with only the standard axioms (propext, choice, Quot.sound) and contains no `sorry`. Main theorems:

- `PhiP.conjecture_7_3_zero_set`: H(x) = 0 ↔ ∃ D, `IsDiagram (n−2) (p−2) D` ∧ `InRegion (Xof x) D`, for p ≥ 3, n ≥ 2, (p−2) ∣ (n−2).
- `PhiP.conjecture_7_3_regions_disjoint`: a point in the regions of two diagrams forces the diagrams to be equal.
- `PhiP.conjecture_7_3_region_nonempty`: every diagram's region contains a point.
- `PhiP.HGY_eq_Hphi`: H^{φ^p} = H for p ≥ 5.
- `PhiP.gimenezUmbert_yeats_conjecture`: zeros of H^{φ^p} are exactly the regions, for p ≥ 5.

The definitions transcribe the papers directly: `Xof` (x\_0 := 0), `DeltaTrop` (eq. 2.8, with min over the index interval), `fab` (eq. 2.15), `Hphi` (eq. 7.4, summed over 1 ≤ a < b ≤ n), `IsDiagram` (chords as sets of points of size p − 2, pairwise disjoint, covering, no two crossing), `Surrounds` (every point of one chord lies strictly between two points of the other) and `InRegion` (the two bullets), and `HGY` (the X condition written as "b − a + 1 or b − a − 1 is divisible by p − 2", which is the listed set {1, p−3, p−1, 2p−5, …}).

## Numerical check

[check.py](check.py) tests every weak ordering of the points for (n, p) = (6, 4), (8, 4), (8, 5), (6, 6), (10, 6): H vanishes exactly on the union of the regions, and each zero lies in exactly one region; the number of diagrams is the Fuss–Catalan number. It also checks H^{φ^p} = H on random integer points for p = 5, 6, 7. It runs in about 25 seconds.

## Earlier work

The conjecture and the function H are due to Cachazo and Giménez Umbert; the case p = 4 was proved by Giménez Umbert and Yeats by a different route (bounding diagrams and their Lemmas 2.3 and 2.4), and the closed form is their conjecture. We found no earlier proof of the general case. We searched GitHub (issues, repository descriptions and READMEs, code), Zenodo and DataCite (including deleted records), the large AI-written result collections we know of, and the ten works that cite either paper (all searched in full text); neither arXiv paper has a later version. Giménez Umbert's 2023 thesis was not read.
