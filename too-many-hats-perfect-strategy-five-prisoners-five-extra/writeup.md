# A perfect hat strategy for five prisoners and five extra hats

**AI-assisted proof (Claude)**

## The question
Pratt, Wagon, Wiener and Zielinski, "Too Many Hats", Math. Intelligencer 41 (2019); arXiv 1810.08263.
- Setup: n prisoners stand in a line. There are n + k hats of distinct colours, and k of them are discarded. Each prisoner sees the hats in front of them and hears the earlier guesses.
- A strategy is *perfect* if it wins with probability 1/(k+1), the most possible.
- Their Theorem 1: a perfect strategy exists iff the arrangement graph A_{n+k,n} has an independent set of size (n+k)!/(k+1)!. Equivalently, an ordered design OD_1(n−1, n, n+k) exists.
- Their Question 2: "In particular, is there a perfect strategy when n = k = 5?" In the body they call it "an interesting open question". In their Table 1 it is the first blank entry of row n = 5 after k = 4.

## Result
**Yes.** There is an independent set X of size 10!/6! = 5040 in A_{10,5}. Equivalently, there is an ordered design OD_1(4, 5, 10). So five prisoners with five extra hats have a perfect strategy, which wins with probability exactly 1/6.

- Colours are 0–9, read as the projective line over F_9. An element a + bi of F_9 (with i² = −1) is colour 3a + b, and ∞ is colour 9.
- X is a union of 14 orbits of PSL(2,9), which acts on colours only. Each orbit is regular, of size 360.
- The orbit representatives are 01234, 01245, 01258, 01263, 01279, 01286, 01297, 01327, 01349, 01356, 01364, 01378, 01382, 01395.
- X is also invariant under PGL(2,9) and under reversing positions 1 and 5 together with swapping 2 and 4.
- The full list is in data/perfect_set_5040.txt.

## How it was found and checked
- Condition: a set is a perfect independent set iff every "line" contains exactly one member. A line fixes four positions and leaves six colours possible for the fifth.
- Search: the exact-cover problem reduced by a symmetry group and solved with a SAT solver (code/od.py). With PSL(2,9) it has 84 vertex orbits and 70 line orbits and is solved instantly. The groups Z5×Z5, AGL(1,9) and S3 on positions give UNSAT.
- Check: code/chk.py independently verifies 5040 distinct injective 5-tuples, with every one of the 25,200 lines hit exactly once.
- Sanity tests: the code reproduces the known n = 5, k = 4 set (SAT) and n = 4, k = 3 (no perfect set, as in the paper).

## Lean
lean/TooManyHatsFive.lean (Lean 4.36, Mathlib; axioms propext, Classical.choice, Quot.sound; no sorry, no native_decide).
- The game is formalised: prisoner i sees hats j > i and hears guesses j < i (`view`, `play`).
- `Hats.any_strategy_le`: every strategy wins on at most 5040 of the 30,240 placements.
- `Hats.perfect_strategy`: the strategy `sPer` wins on exactly 5040, so the win probability is exactly 1/6.
- `Hats.perfect_design`: 5040 words, no two at Hamming distance 1 (an OD_1(4,5,10)).
- The table is one big natural number. `decide +kernel` checks that every line has exactly one member.

## Earlier claims
- The paper has two citers in OpenAlex; neither addresses this (one is Bašić–Uljarević, Discrete Math. 2026).
- Also searched: GitHub code, issues and READMEs; isitsolved/journal; blakestone-x/math; MathNotSlop; He's index; the web ("ordered design" t = 4).
- Known for strength 4 with λ = 1: OD_1(4,11,11) (M11), which restricts to OD_1(4,5,11), the k = 6 entry; OD_1(4,5,9) (this paper; Jin–Zhu–Gu–Sun, Mathematics 2022, via Latin matchings). No OD_1(4,5,10) was found.
- Injection codes, where this set is a code of minimum distance 2: Dukes–Ihringer–Lindzey (arXiv 1912.04500, IEEE Trans. IT 2020), read. Their LP table has no entry for (n,k,d) = (10,5,2), and they give no construction.
- Also read: Bierbrauer and Edel, "Theory of perpendicular arrays" (no array or design with t = 4 on 10 points; for PGL(2,q) it gives strength 3 only), and Lindzey's slides on injection codes with Dukes and Ihringer (no entry for n = 10, k = 5, d = 2).
- Not read: Dukes, "Coding with injections" (Des. Codes Cryptogr. 65, paywalled; its 15 citers were listed and none is relevant); Bierbrauer's chapter VI.38, "Ordered designs, perpendicular arrays and permutation sets", in the Handbook of Combinatorial Designs (2nd ed., 2007), the paper's reference [1].
- We found no earlier answer, but the unread sources above could contain this design.

## Also: nine extra hats
Five prisoners with nine extra hats also have a perfect strategy (an OD₁(4, 5, 14), 24,024 words, a union of 22 orbits of PSL(2,13)), with its own Lean file: see [nine-extra-hats/writeup.md](nine-extra-hats/writeup.md).

## Still open from the paper
Questions 1 and 3; α_{7,4} ∈ [204, 206]; α_{9,7} ∈ [50880, 60479].
