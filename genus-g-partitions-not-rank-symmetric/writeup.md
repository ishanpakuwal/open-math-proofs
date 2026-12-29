# Genus g partition posets are not rank-symmetric for g ≥ 2 (Yip's Conjecture 4.16)

**AI-assisted proof (Claude)**

**Lean status:** complete. `lean/YipGenus.lean` proves the theorem (`Yip.yip_conjecture_4_16`) with no `sorry` and standard axioms only.

## The conjecture

M. Yip, *Genus one partitions*, MMath thesis, University of Waterloo, 2006, Section 4.6.
Π^g\_n is the set of partitions of [n] of genus g, under refinement. Its rank function is
rk(π) = n − 2g − bk(π), where bk is the number of blocks, and its rank is n − 2g − 2. Yip proved that
Π⁰\_n and Π¹\_n are symmetric chain orders, hence rank-symmetric, and conjectured:

> **Conjecture 4.16.** For g ≥ 2 and n > 2g + 2, Π^g\_n is not rank-symmetric.

Genus: write a partition π as the permutation whose cycles are its blocks, each in increasing order, and let
ζ = (1 2 … n). Then bk(π) + cyc(π⁻¹ζ) = n + 1 − 2g(π) (Yip, Definition 2.4, via the Euler–Poincaré formula).

## Theorem

For g ≥ 2 and n ≥ 2g + 3:

  W\_bottom := #{π of genus g with n − 2g blocks} ≥ C(n, 2g+2) + 1 > C(n, 2g+2) = #{π of genus g with 2 blocks} =: W\_top.

Why these are the extreme ranks: since cyc(π⁻¹ζ) ≥ 1, the genus formula gives bk(π) = n + 1 − 2g − cyc ≤ n − 2g, so n − 2g is the largest block count (rank 0). The one-block partition has π⁻¹ζ = identity, so cyc = n and the genus is 0. Hence for g ≥ 1 every genus-g partition has at least 2 blocks (rank n − 2g − 2). Both counts are positive for n ≥ 2g + 2, so these really are the bottom and top ranks.

Rank symmetry would need W\_bottom = W\_top (ranks 0 and n − 2g − 2), so Conjecture 4.16 holds. (For n = 2g + 2 both are 1.)

## Proof

**Lemma A (two blocks).** Let π = {A, B}, and read the cyclic word w ∈ {a, b}^n. Suppose it has 2t runs (t ≥ 1).
Then g(π) = t − 1.

*Proof.* σ = π⁻¹ζ sends i to the block-predecessor of i + 1. If i and i + 1 are in the same block, σ(i) = i.
Otherwise i ends a run R\_j and i + 1 starts R\_{j+1}. The predecessor of i + 1 in its block is the last element
of R\_{j−1}, since runs alternate. So σ cycles the 2t run ends in one cycle (end R\_j → end R\_{j−1}), and fixes
the other n − 2t points. Hence cyc(σ) = n − 2t + 1, and 2 + (n − 2t + 1) = n + 1 − 2g gives g = t − 1. ∎

A two-block partition is determined by its set of run boundaries (positions i with i and i + 1 in different
blocks, cyclically), which can be any even, non-empty subset. Hence **W\_top = C(n, 2g + 2)**.

**Lemma B (singletons).** Removing a singleton block {x} (and closing up the labels) keeps the genus.

*Proof.* π fixes x, so σ(x − 1) = x and σ(x) = π⁻¹(x + 1). For the smaller partition, x − 1 ↦ π⁻¹(x + 1).
So x just sits inside one cycle of σ: cyc drops by 0, while n and bk both drop by 1. ∎

**The family F.** For each S ⊆ [n] with |S| = 2g + 2, split S into its odd-indexed and even-indexed elements
(in increasing order), and make every other point a singleton. On S this is a two-block partition with 2g + 2
runs, so its genus is g (Lemmas A and B). It has 2 + (n − 2g − 2) = n − 2g blocks, and S is recovered as the union
of its non-singleton blocks. So |F| = C(n, 2g + 2).

**One more.** On [2g + 3] take

  A = {1, 3, …, 2g − 1, 2g + 2}, B = {2, 4, …, 2g}, C = {2g + 1, 2g + 3}

(the word (ab)^g c a c). Then σ = π⁻¹ζ is: i ↦ i − 1 for 2 ≤ i ≤ 2g − 1, 1 ↦ 2g, 2g ↦ 2g + 3,
2g + 3 ↦ 2g + 2, 2g + 2 ↦ 2g + 1, and 2g + 1 ↦ 2g − 1. That is one (2g + 3)-cycle. So 3 + 1 = (2g + 3) + 1 − 2g, and
the genus is g. Padding with n − 2g − 3 singletons (Lemma B) gives a genus-g partition of [n] with n − 2g blocks.
For g ≥ 2 it has three non-singleton blocks (|B| = g ≥ 2), so it is not in F. Hence W\_bottom ≥ C(n, 2g + 2) + 1. ∎

Remark. Every member of W\_bottom whose non-singleton part has exactly two blocks lies in F (by Lemma A it
must alternate on 2g + 2 points). So W\_bottom − W\_top counts the genus-g partitions with n − 2g blocks and at
least three non-singleton blocks.

## Checks (computed)

`scripts/whitney_numbers.py` counts partitions by genus and number of blocks for n ≤ 11
(`scripts/whitney_numbers_output.txt`). It confirms W\_top = C(n, 2g + 2) and W\_bottom > W\_top in every case g ≥ 2,
n ≥ 2g + 3. For example g = 2: n = 7: 21 vs 7; n = 10: 2835 vs 210; n = 11: 8547 vs 462 (Cori–Hetyei's
Table 3 lists the same genus-2 rows). `scripts/extra_partition_search.py` found the extra partition pattern.

## Lean

`lean/YipGenus.lean` (877 lines, Lean 4.36 with Mathlib) proves the whole theorem. It compiles in about 45 s, uses only the standard axioms (propext, Classical.choice, Quot.sound), and has no sorry or native\_decide.

Headline: `Yip.yip_conjecture_4_16 (n g : ℕ) [NeZero n] (hg : 2 ≤ g) (hn : 2 * g + 3 ≤ n) : ¬ RankSymmetric n g`.

Definitions, all on `Fin n` (0-indexed):
- A partition of [n] is a Mathlib `Finpartition (univ : Finset (Fin n))`.
- α\_π (`piP`) sends each point to the next element of its block, going around cyclically. So the blocks become increasing cycles.
- ζ (`zeta`) is i ↦ i + 1 mod n, the cycle (1 2 ⋯ n).
- σ (`sigmaP`) is α\_π⁻¹ ζ.
- `cyc f` is the number of cycles of f, fixed points included (the parts of Mathlib's `Equiv.Perm.partition`).
- `IsGenus P g` means 2g + bk(π) + cyc(α\_π⁻¹ζ) = n + 1, the Euler–Poincaré formula.
- `rankCount n g j` counts genus-g partitions with bk(π) + 2g + j = n (rank j).
- `RankSymmetric n g` means rankCount j = rankCount (n − 2g − 2 − j) for all j ≤ n − 2g − 2.

The proof in Lean follows the hand proof:
- `top_runs` and `top_inj` show a two-block genus-g partition has exactly 2g + 2 run ends, and its run ends determine it. Hence W\_top ≤ C(n, 2g+2).
- `famF_genus`, `famF_parts` and `famF_nontriv` cover the alternating family. Its σ is a single n-cycle (shown with an explicit "clock" function), which proves the genus without the singleton-removal lemma.
- `extra_genus`, `extra_parts` and `famF_three` cover the extra partition (ab)^g c a c, padded with singletons.

## Status

Fully proved, by hand and in Lean.

## Earlier work

- Yip 2006 (conjecture; the genus-2 table there has two wrong entries for n = 11, corrected by Cori–Hetyei).
- Cori–Hetyei, *Counting partitions of a fixed genus* (EJC 25(4) 2018, arXiv:1710.09992), compute the genus-2
  numbers up to n = 12 and prove Yip's genus-one formula (Conjecture 3.15) in arXiv:1306.4628. They do not
  state Conjecture 4.16 as settled.
- Coquereaux's compendium (arXiv:2305.01100) mentions Yip only for Conjecture 3.15.
- Zuber, Counting partitions by genus I (arXiv:2303.05875), and Hock, Genus permutations and genus partitions (arXiv:2306.16237), count genus-g partitions, but neither mentions rank symmetry or Conjecture 4.16.
- The statement of Conjecture 4.16 and the rank function were checked against Yip's thesis (UWSpace copy, Section 4.6, p. 78; rank function in Section 4.2).
- Cori–Hetyei's genus-one paper (arXiv:1306.4628) recalls only that Yip proved the genus-one poset rank-symmetric.
- No earlier claim was found in GitHub issues, code and READMEs, DataCite (Zenodo), indexes of AI-written preprints and results, or the twelve papers that OpenAlex lists as citing Cori–Hetyei, Zuber, Hock or Coquereaux (those on arXiv were text-searched).
