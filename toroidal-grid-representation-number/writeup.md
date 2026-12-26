# Toroidal grids with 3 or 4 rows are 3-representable: a counterexample to the Alshammari–Kitaev–Pyatkin conjecture

**AI-assisted proof (Claude)**

## The question

A word *w* **represents** a graph *G* if its letters are the vertices of *G* and two distinct letters *x*, *y* alternate in *w* (the occurrences of *x* and *y* read as xyxy… or yxyx…) exactly when *xy* is an edge. If every letter occurs *k* times, *w* is *k*-uniform. The **representation number** R(G) is the least *k* for which a *k*-uniform representing word exists.

Alshammari, Kitaev and Pyatkin, *On the representation number of grid graphs and cylindric grid graphs* (arXiv:2507.16469, 2025), found R for grids and cylindric grids. For toroidal grids C_m □ C_n, they showed R(C_3 □ C_3) = R(C_3 □ C_4) = 3 and stated:

> **Conjecture 1.** If m, n ≥ 3 and m + n ≥ 8, then R(C_m □ C_n) ≥ 4.

The conjecture is listed as open in the 10m-u open-problems catalogue (Q3064). It is also stated as an open `Prop` in Google DeepMind's Lean formalization of the paper (formal-papers-2025, `SimpleGraph.ToroidalGridWordRepConjecture`).

## Result

**Theorem 1.** R(C_3 □ C_n) = 3 for every n ≥ 3.

**Theorem 2.** R(C_4 □ C_n) = 3 for every n ≥ 6. (For n = 4 and 5 a SAT solver finds no 3-uniform word; see below.)

So the conjecture is false. The 3 × n tori with n ≥ 5 and the 4 × n tori with n ≥ 6 are all counterexamples. The smallest is C_3 □ C_5, where m + n = 8.

The lower bound R ≥ 3 is known. A prism C_m □ K_2 (m ≥ 3) is not 2-representable, which the paper uses for its cylindric-grid results; DeepMind's formalization proves it as `three_le_repNumber_prismGraph`. Two neighbouring columns of C_m □ C_n (n ≥ 3) induce a prism, and an induced subgraph never has a larger representation number, so R(C_m □ C_n) ≥ 3. The new part is the upper bound: n ≥ 5 for three rows, n ≥ 6 for four rows.

Vertices are written ij (or i:j) = (row i mod m, column j mod n). Two vertices are adjacent when they are in the same column with rows differing by ±1 mod m (for m = 3, any two rows), or in the same row with columns differing by ±1 mod n.

## Three rows

**n = 5, 6, 8.** SAT search gave explicit 3-uniform words (word_3x5.txt, word_3x6.txt, word_3x8.txt). For n = 5:

```
20 04 00 14 23 24 22 03 10 04 13 23 02 03 14 12 13 21 22 20 24 23 01 00 11 21 02 01 12 22
04 03 02 10 11 14 13 12 20 21 00 01 10 24 11
```

**n ≥ 7: one block-periodic family.** Set

| position p   | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|--------------|---|---|---|---|---|---|---|---|---|
| row ROWS[p]  | 0 | 2 | 2 | 2 | 1 | 1 | 1 | 0 | 0 |
| shift OFFS[p]| 4 | 3 | 1 | 0 | 2 | 1 | 0 | 2 | 1 |

Block B_t is the nine letters (ROWS[p], t + OFFS[p] mod n) for p = 0, …, 8. Put W_n = B_0 B_1 ⋯ B_{n−1}. Each vertex (i, c) appears once in block t for each position p with ROWS[p] = i and t ≡ c − OFFS[p], so W_n is 3-uniform. For n = 7 it reads

```
04 23 21 20 12 11 10 02 01 05 24 22 21 13 12 11 03 02 06 25 23 22 14 13 12 04 03 00 26 24 23
15 14 13 05 04 01 20 25 24 16 15 14 06 05 02 21 26 25 10 16 15 00 06 03 22 20 26 11 10 16 01 00
```

**Claim.** W_n represents C_3 □ C_n for every n ≥ 7.

*Proof.* For n = 7 and n = 8 this is a direct check by computer. Now let n ≥ 9.

Two facts are used.

**(a) Rotation.** In a uniform word, moving the first letter to the end does not change which pairs alternate. This is standard: a pair x, y alternates in a uniform word exactly when the occurrences interleave cyclically. So we may read W_n cyclically from any block.

**(b) Windows.** The vertex (i, c) appears only in blocks c − OFFS[p], with OFFS[p] ∈ {0, …, 4}. So all three occurrences lie in the window of five blocks c − 4, …, c.

Take x = (i, c) and y = (i′, c + δ). Swapping x and y if needed, assume 0 ≤ δ ≤ n/2.

- **δ ≥ 5.** Then n ≥ 10 and 5 ≤ δ ≤ n − 5, so the windows of x and y are disjoint arcs of the cycle of blocks. Read from block c − 4, the word has all of x before all of y (xxxyyy), so x and y do not alternate. They are also not adjacent, because their columns differ by at least 2 in both directions.
- **δ ≤ 4.** Read from block c − 4. Both windows lie in the nine blocks c − 4, …, c + 4, which are distinct since n ≥ 9. So the relative order of the six occurrences depends only on (i, i′, δ), and not on n or c. Adjacency doesn't depend on n either: x and y are adjacent exactly when δ = 0 and i ≠ i′, or δ = 1 and i = i′. This uses δ ≤ 4 < n − 1.

So for n ≥ 9, every pair falls into one of finitely many patterns (i, i′, δ ≤ 4), and each pattern behaves the same as in W_9. The computer check of W_9 covers every such pattern. ∎

Together with the paper's words for n = 3, 4 and the SAT words for n = 5, 6, every 3 × n torus is 3-representable.

## Four rows

The single-column block trick does not work for four rows (see "Computed, not proved"). A block covering two columns does work, and handles even n. Odd n needs one fixed connecting piece. Everything is in family4.py.

**Even n ≥ 8.** Take the 24-slot block

ROWS = 3 0 0 0 2 3 1 0 2 2 3 2 2 3 0 1 1 2 0 1 1 1 3 3
OFFS = 4 2 1 3 2 2 2 2 3 1 1 2 0 5 0 3 1 1 1 0 2 1 3 2

and set B_t = the letters (ROWS[p], 2t + OFFS[p] mod n). Then W_n = B_0 B_1 ⋯ B_{n/2−1}. Each row has three slots with even shift and three with odd shift, so every vertex appears exactly three times.

**Odd n ≥ 9.** Take W_n = Y X_2 X_3 ⋯ X_k, where:

- k = (n − 3)/2;
- X_j = the letters (ROWS[p], 2j + 1 + OFFS[p] mod n);
- Y is a fixed 60-letter word on columns 0 to 8, found by SAT:

```
3:4 2:2 2:3 2:1 0:2 0:3 3:2 2:4 1:2 2:0 2:2 0:1 0:2 0:0 3:1 1:1 2:1 0:1 1:0 1:3 1:2 3:3 1:1 3:2 2:3 0:4 0:3 3:5 3:6 3:7
3:4 0:5 0:6 2:5 3:5 1:4 1:5 0:4 3:3 0:2 0:5 1:3 0:3 2:2 2:4 1:4 2:6 1:6 2:3 1:2 1:3 3:4 0:4 2:5 2:4 1:5 3:6 3:5 1:4 3:8
```

(Here r:c is the vertex in row r and column c mod n.) Y supplies exactly the occurrences that the X blocks leave missing, so W_n is 3-uniform. The same connecting piece with no extra block (36 letters) is impossible: SAT says UNSAT.

**n = 6, 7.** These use SAT words (word_4x6.txt, word_4x7.txt).

**Why the families work for every n.** This is the window argument from three rows, made exact.

*Labels.* Write each letter with an integer label, before reducing mod n:

- Even family: B_t holds labels 2t + OFFS[p], so its label interval is I(B_t) = [2t, 2t+5]. There are n/2 blocks.
- Odd family: Y holds labels 0 to 8, so I(Y) = [0, 8], and X_j holds labels 2j + 1 + OFFS[p], so I(X_j) = [2j+1, 2j+6]. There are k = (n−3)/2 blocks, in the cyclic order Y, X_2, …, X_k.

In the odd family, the last block X_k has I = [n−2, n+3], and the following Y is [n, n+8]. So, going once around the cycle of blocks, both the left and the right endpoints of the intervals strictly increase, and they come back shifted by n. Every interval has length at most 8 < n. Hence, for any integer interval J of length less than n − 8, the blocks whose interval meets a lift of J form one contiguous arc of blocks. The same holds in the even family.

*Step 1: far pairs.* Let u = (i, c) and v = (i′, c′). Every occurrence of u lies in a block whose interval contains a lift of c, so in an arc A(c). Suppose c and c′ are at cyclic distance 9 or more. Then no block contains both, because an interval of length ≤ 8 can't hold lifts of both. So A(c) and A(c′) are disjoint arcs. Read the word from the start of A(c): all of u comes before all of v. So u and v do not alternate. They are not adjacent either, since their columns differ by at least 2.

*Step 2: near pairs.* Now let c′ = c + d with 0 ≤ d ≤ 8. All six occurrences lie in the arc R(c) of blocks whose interval meets [c, c+8].

- Odd family: an X_j meets [c, c+8] only when (c−6)/2 ≤ j ≤ (c+7)/2. That is at most 7 blocks, plus possibly Y, so R(c) has at most 8 blocks. Its X-labels lie in [c−5, c+13]. Y belongs to R(c) exactly when c ∈ [−8, 8] (mod n), and then its labels 0 to 8 lie in [c−8, c+16].
- Even family: B_t meets [c, c+8] only when (c−5)/2 ≤ t ≤ (c+8)/2, so at most 7 blocks, with labels in [c−5, c+13].

So every label in R(c) lies in a window of 25 consecutive integers (19 for the even family). Suppose n ≥ 25 (odd) or n ≥ 20 (even), and also there are more blocks than |R(c)|; both hold for odd n ≥ 27 and even n ≥ 20. Then three things follow:

1. R(c) is a proper arc.
2. A letter in R(c) belongs to u exactly when its label equals c, and to v exactly when its label equals c + d.
3. Since d ≤ 8 < n/2, u and v are adjacent exactly when d = 0 and the rows differ by ±1 mod 4, or d = 1 and the rows are equal. This doesn't depend on n.

By the rotation fact, u and v alternate exactly when their occurrences alternate inside the substring R(c). So the pair is decided by the substring R(c), with its letters written by integer label, together with c, d and the rows.

*Step 3: every pattern already occurs at a checked n.*

- **Odd family, R(c) contains Y** (c ∈ [−8, 8]). The blocks of R(c) are Y, the first few X_j (labels 2j+1+OFFS, independent of n) and the last few X_{k−a}. The lifted labels of X_{k−a} are 2(k−a)+1+OFFS[p] − n = OFFS[p] − 2a − 2, also independent of n. With more than 8 blocks, the blocks before and after Y are distinct. So the substring, and hence the pair pattern, is the same for every odd n ≥ 27.
- **R(c) contains no Y** (both families). R(c) is a run of consecutive X blocks (or B blocks). Moving the run one block shifts every label by 2. So the pattern for (c, d, rows) equals the pattern for (c−2, d, rows), as long as both runs avoid Y. The pattern therefore depends only on the parity of c, on d and on the rows. The Y-free values are c ∈ [9, n−9], and moving down by 2 stays inside this range, so every Y-free pattern already occurs at c = 9 or c = 10. Both are available once n ≥ 27 (odd). In the even family, which has no Y at all, they occur for every even n ≥ 20.

So every pair in W_n with odd n ≥ 27 behaves exactly like a pair in W_27, and every pair with even n ≥ 20 behaves like a pair in W_20. The computer checks W_27 and W_20 directly, and also every smaller case (even n = 8 to 18, odd n = 9 to 25). The checks in fact go up to 40 (even) and 61 (odd); see verify4_output.txt. ∎

## Checks

- check_words.py is a direct brute-force checker. It reads a word and tests every pair of vertices: alternation in the linear word against torus adjacency.
- It confirms the SAT words for 3 × 5, 3 × 6, 3 × 7 and 3 × 8, and the family W_n for every n from 7 to 60 (verify_output.txt; 58 checks, all True; the four-row checks are in verify4_output.txt). The proof needs only n = 7, 8, 9; the rest is a sanity check of the window argument.
- family.py builds W_n for three rows. family4.py builds the four-row words (word for even n, word_odd for odd n).
- check_words.py confirms the four-row family for every even n from 8 to 40 and every odd n from 9 to 61. It also confirms the SAT words for 4 × 6 and 4 × 7.
- lean/TorusWords.lean is a self-contained Lean 4 file (core Lean 4.15, no Mathlib). Using `decide`, it checks that the explicit words for 3 × 5, 3 × 6, 3 × 7, 3 × 8, 4 × 6 and 4 × 7 are 3-uniform and represent the torus. A deliberately corrupted word is rejected. So the smallest counterexample, 3 × 5, is machine-checked. The infinite families are proved in ToroidalGrids.lean; see the last section.
- A second check by Claude went through the window argument and found no gap; a separate checker confirmed W_n for n = 7 to 14 and the 3 × 5 word.

## Computed, not proved

- SAT (pysat, CaDiCaL) also finds 3-uniform words for C_5 □ C_6, C_5 □ C_7 and C_6 □ C_6, as well as C_4 □ C_6, C_4 □ C_7 and C_4 □ C_8 (word_4x6.txt and so on; each confirmed by check_words.py). So the conjecture fails well beyond three rows.
- SAT finds no 3-uniform word for C_4 □ C_4, C_4 □ C_5 or C_5 □ C_5, so these three tori have representation number at least 4. (R(C_4 □ C_4) ≥ 4 is also known independently: C_4 □ C_4 is the 4-cube.)
- This suggests a corrected statement: R(C_m □ C_n) = 3 for all m, n ≥ 3 except {m, n} = {4, 4}, {4, 5}, {5, 5}. That is proved here for m = 3 and m = 4. For m ≥ 5 it is a conjecture backed by the cases above.
- A one-column repeating block, like the one used for three rows, does not exist for four rows when the column shifts are at most 6 (exhaustive search).

## Earlier claims

No claim found as of 2026-12-26. Searches covered GitHub code search for the arXiv number and title words (only DeepMind's formalization turned up, and it lists the conjecture as open), Zenodo, and the usual solved-conjecture collections.

## Files

writeup.md, check_words.py, family.py, word_3x5.txt to word_3x8.txt, word_4x6.txt, word_4x7.txt, word_4x8.txt, word_5x6.txt, word_5x7.txt, word_6x6.txt, family4.py, verify_output.txt, verify4_output.txt, ToroidalGrids.lean, lean/TorusWords.lean

## Lean check

File: [ToroidalGrids.lean](ToroidalGrids.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean ToroidalGrids.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** both theorems. `torus3` is R(C_3 □ C_n) = 3 for every n ≥ 3, `torus4` is R(C_4 □ C_n) = 3 for every n ≥ 6, and `conjecture_false` refutes the conjecture as stated in the paper.
- **Assumed:** nothing beyond Mathlib.
- **By hand only:** the facts that 4 × 4, 4 × 5 and 5 × 5 need at least 4, which come from a SAT solver.
