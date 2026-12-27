# Counting 321-avoiding and Baxter king permutations

**AI-assisted proof (Claude)**

## The problems

A **king permutation** σ ∈ S_n has |σ(i+1) − σ(i)| > 1 for every i. In other words, no two neighbouring entries are consecutive values. Li and Kitaev, *King permutations and partially ordered patterns* (Integers 2026, paper A59; Zenodo 19949822), pose two open enumeration problems (catalogue Q1364 and Q1365):

1. Enumerate king permutations that avoid 123, or equivalently 321. Reversal preserves the king property and swaps 123 with 321.
2. Enumerate Baxter king permutations. Baxter means avoiding the patterns 2-41-3 and 3-14-2, where the middle two entries must be adjacent.

## Results

Let c(z) = (1 − √(1−4z))/(2z) be the Catalan generating function, and B(z) = Σ B_n z^n the Baxter numbers (1, 1, 2, 6, 22, 92, …).

**Theorem 1.** Put I = x/(1+x). The generating function of 321-avoiding king permutations is

K(x) = c(I) / (1 + x² c(I)).

Equivalently, K is the power-series root of

x(1 + x + x² + x³ + x⁴) K² − (1 + x + 2x² + 2x³) K + (1 + x) = 0.

The sequence starts 1, 1, 0, 0, 2, 6, 13, 30, 76, 198, 518, 1366, 3640, 9789, … The dominant singularity is at x = 1/3, so the counts grow like 3^n n^(−3/2).

**Theorem 2.** The generating function of Baxter king permutations is

K_Bax(x) = B( x(1−x)/(1+x) ).

The sequence starts 1, 1, 0, 0, 0, 2, 8, 32, 120, 468, 1858, 7582, 31570, 134038, … The counts grow like ρ^(−n), up to a power of n, where ρ = (7 − √17)/16 is the root of x(1−x)/(1+x) = 1/8. So the growth rate is 1/ρ ≈ 5.56.

## Proof

**Inclusion–exclusion over marked bonds.** A *bond* of π is a position i with |π(i+1) − π(i)| = 1. Then

#king permutations in a class = Σ over π in the class, Σ over sets S of bonds of π, of (−1)^|S|.

Take a pair (π, S). The maximal runs of marked bonds cut π into *blocks*. Each block occupies consecutive positions and holds consecutive values, in increasing or decreasing order. (A run of steps ±1 through distinct values has to be monotone.) Collapse each block to one point to get a permutation τ. Conversely, τ together with a choice of block for each point gives back (π, S). A block is described by its length ℓ ≥ 1 and, when ℓ ≥ 2, its direction. It has ℓ − 1 marked bonds, so it carries weight (−1)^(ℓ−1) x^ℓ.

**Lemma A (Baxter).** π is Baxter if and only if τ is Baxter.

*Proof.* Look at an occurrence of 2-41-3 in π: positions i < j < j+1 < k with π(j+1) < π(i) < π(k) < π(j).

- The 4 and the 1 cannot be in the same block, because their values would then be consecutive and leave no room for the 2 and the 3.
- The 2 cannot be in the block of the 4. That block is an interval of values; if it held the 2, the value of the 3 would also be in that block, yet the 3 sits after position j+1, outside the block.
- In the same way, the 3 is not in the block of the 1.
- The 2 and the 3 are in different blocks, since the blocks of the 4 and the 1 lie between them.

So the four entries are in four different blocks, and the blocks of the 4 and the 1 are next to each other. Blocks are intervals of positions and of values, so collapsing them keeps the order between blocks. This gives a 2-41-3 occurrence in τ, again with the middle pair adjacent.

Conversely, take an occurrence in τ. Choose the last entry of the "4" block and the first entry of the "1" block, which are adjacent in π, plus any entries of the other two blocks. This is an occurrence in π. The pattern 3-14-2 works the same way. ∎

So every point of a Baxter permutation τ can take any block. The weight of one point is

w = x + 2 Σ_{ℓ≥2} (−1)^(ℓ−1) x^ℓ = x − 2x²/(1+x) = x(1−x)/(1+x),

and K_Bax(x) = Σ_τ w^|τ| = B(w). This proves Theorem 2.

**Lemma B (321).** π avoids 321 if and only if (a) τ avoids 321, and (b) every decreasing block has length 2 and sits at a point p of τ that is a singleton direct-sum component of τ, meaning every entry before p is smaller and every entry after p is larger.

*Proof.* Take an occurrence of 321 in π.

- If its three entries are in three different blocks, it collapses to a 321 in τ.
- If two entries are in one block, that block is decreasing (it holds a 21). The third entry is either larger and before the block, or smaller and after it. So the point p has a larger entry before it or a smaller one after it in τ, which is exactly what (b) forbids.
- If all three are in one block, that block is decreasing with length ≥ 3.

Conversely, if (a) or (b) fails, the same three cases give a 321 in π. ∎

A 321-avoiding permutation is a direct sum of indecomposable ones. If D(z) counts the indecomposables, then c(z) = 1/(1 − D(z)), so D = 1 − 1/c. The singleton component is the term z of D.

Ordinary points take only increasing blocks, with weight I = Σ_{ℓ≥1} (−1)^(ℓ−1) x^ℓ = x/(1+x). A point that is a singleton component may also take the decreasing block of length 2, which has weight −x². So

K(x) = 1 / (1 − (D(I) − I + (I − x²))) = 1 / (1/c(I) + x²) = c(I)/(1 + x² c(I)).

Substitute c = K/(1 − x²K) into c = 1 + I c² and clear denominators. This gives the quadratic in Theorem 1. ∎

## Checks

- count_321_king.py counts 321-avoiding king permutations exactly, by a memoized left-to-right search, for n ≤ 24. All 25 values agree with Theorem 1.
- count_baxter_king.c counts Baxter king permutations by brute force for n ≤ 12, and they agree with Theorem 2.
- check_formulas.py expands both generating functions; the output is in check_output.txt.
- Before the proof, the quadratic in Theorem 1 was found by fitting a polynomial equation to the 25 computed terms (18 unknowns), and it matched.

## Earlier claims

**Claimed earlier.** Z. He, "Marked bonds and exact enumeration of four classes of king permutations" ([Zenodo 24700481](https://zenodo.org/records/24700481), 1 December 2026), states answers to both problems solved here and to two more from the same paper. Zenodo deleted the record as spam on 18 December. We read the statements in the [paper](https://github.com/eli3360593302-hue/published-preprints/blob/main/papers/c3-7504/v1.0/Marked%20bonds%20and%20exact%20enumeration%20of%20four%20classes%20of%20king%20permutations.pdf), not its proofs. Its Theorems 1 and 2 cover both problems. M. Turan, "On 321-avoiding king permutations" ([Zenodo 25497214](https://doi.org/10.5281/zenodo.25497214), 21 December 2026), also states a formula for the 321-avoiding case. We read its abstract only. [sparklesviii23/solved-conjectures](https://github.com/sparklesviii23/solved-conjectures/tree/main/results/combinatorics/li-kitaev-2026-problem-1) (14 December 2026) also states a generating function for the 321-avoiding case. We read its summary only. The proofs here were found separately and are checked in Lean. The published paper lists both problems as open.

## Files

writeup.md, count_321_king.py, count_baxter_king.c, check_formulas.py, check_output.txt

## Lean check

File: [KingPermutations.lean](KingPermutations.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean KingPermutations.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** both theorems, for the actual counts of permutations. `king_321` and `king_321_quadratic` are Theorem 1, and `baxter_king` is Theorem 2 (the generating function of Baxter king permutations in terms of that of Baxter permutations).
- **Assumed:** nothing beyond Mathlib.
- **By hand only:** the growth rate, and the known formula for the number of Baxter permutations if one wants explicit numbers in Theorem 2.
