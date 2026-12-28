# sat(n, [T₃⁰, T₃², T₃³]) = 7 for every n ≥ 8 (Dudek–Pikhurko–Thomason, Conjecture 4.12)

**AI-assisted proof (Claude)**

Status: **full solve, complete Lean proof.** `lean/Dpt/Main.lean` proves `conjecture_4_12`: for every n ≥ 8 the least number of columns of an F-saturated n-row matrix is 7. The statement is written from the paper's own definitions. The proof depends only on the standard axioms propext, Classical.choice and Quot.sound, and does not use `native_decide`. The finite step is checked inside Lean by a small search whose correctness is proved, and which the Lean kernel runs with `decide +kernel`.

## The question

A. Dudek, O. Pikhurko, A. Thomason, *On minimum saturated matrices*, arXiv 0909.1970 (Graphs and Combinatorics 29 (2013)).

All matrices are 0-1 matrices. A matrix F is contained in M if some rows and columns of M form F after permuting rows and columns. A **simple** matrix M (no repeated columns) is **F-saturated** if two things hold:

- M does not contain F;
- adding any n-column that is not already in M creates a copy of F.

sat(n, F) is the fewest columns of an F-saturated matrix with n rows.

Let F = [T₃⁰, T₃², T₃³]. This is the 3 × 5 matrix whose columns are 000, 110, 101, 011 and 111. Theorem 4.11 of the paper gives sat(n, F) = 7 for n = 3, 6, 7, sat(n, F) = 9 for n = 4, 5, and sat(n, F) ≤ 7 for n ≥ 8. The paper then states:

> **Conjecture 4.12.** Let F = [T₃⁰, T₃², T₃³]. Then sat(n, F) = 7 for every n ≥ 8.

## Result

**Theorem.** sat(n, F) = 7 for every n ≥ 6. In particular Conjecture 4.12 holds.

The lower bound sat(n, F) ≥ 7 in fact holds for every n ≥ 3.

## Set language

Let M have row set R and columns S₁, …, S_m, each viewed as a subset of R. The *trace* of a column on a triple X = (a, b, c) of rows is its 3-bit pattern there. Write P = {000, 110, 101, 011, 111}. The five columns of F have distinct traces, so:

- M contains F if and only if some triple X has all five patterns of P among the traces of the columns of M.
- If M is F-free, adding a new column T creates F if and only if some triple X has exactly four patterns of P among the old traces, and T's trace on X is the missing one, p_X.

## Step 1: the upper bound (construction)

Let M₇ be the 7 × 7 matrix with these rows:

```
0001111
0011110
0100111
0110110
1001011
1100011
1110010
```

By exhaustive check (`upper.py`), M₇ is simple, F-free and F-saturated. No two of its columns differ in exactly one row.

**Duplication lemma.** Let M be F-saturated, and let r be a row such that no two columns of M differ only in row r. Then the matrix M⁺ obtained by repeating row r is F-saturated, and no two columns of M⁺ differ in exactly one row r or r′.

*Proof.*

- M⁺ is simple.
- M⁺ is F-free. A copy of F in M⁺ cannot use both r and r′, because F has no two equal rows. So the copy lies in M, up to renaming r′ as r.
- Let T be a new column of M⁺.
  - If T(r) = T(r′), then T restricted to the rows of M is not a column of M. So it creates F in M, and the same copy works in M⁺.
  - Otherwise, let T₁ be T with row r′ deleted, and T₂ be T with row r deleted (with r′ renamed r). If T₁ is not a column of M, it creates F, and the copy lifts to M⁺. The same holds for T₂. If both T₁ and T₂ were columns of M, they would be two columns differing only in row r, which is excluded.
- Two columns of M⁺ that differ in r also differ in r′, since they are equal on both rows. So the property is inherited, and the lemma can be applied again. ∎

So the matrices M_n (M₇ with its first row repeated n − 7 times) are F-saturated with 7 columns for every n ≥ 7. This gives sat(n, F) ≤ 7 for n ≥ 7. The paper's own construction (M₆ with one row repeated) uses the same "F has no equal rows" step. Our version adds the hypothesis on r that this step needs. `upper.py` also checks M_n directly for n = 7, …, 12.

## Step 2: reduction to distinct, non-constant rows

**Lemma (row deletion).** Let M be F-saturated, and let row r be either constant (all 0 or all 1) or equal to another row. Then M with row r deleted is F-saturated, with the same number of columns.

*Proof.*

- Deleting r keeps the columns distinct. A constant row does not separate any two columns. If r equals row r′, two columns that differ in r also differ in r′.
- Write N for M without row r. N is F-free, since it is a submatrix of M.
- Let C be a column missing from N. Extend it to Q on the rows of M: set Q(r) equal to the constant value of row r, or set Q(r) = Q(r′) if r duplicates r′. Then Q is missing from M, so [M, Q] contains F.
- That copy of F avoids row r:
  - Every row of F contains both a 0 and a 1, so a constant row of [M, Q] cannot be one of the copy's rows.
  - F has no two equal rows, so the copy cannot use both r and its twin r′. If it uses r, swap in r′.
- So [N, C] contains F. ∎

Now suppose M is F-saturated with n ≥ 3 rows and m ≤ 6 columns. Delete constant and repeated rows one at a time until none is left. This gives an F-saturated matrix M′ with m columns and n′ distinct, non-constant rows.

**Case n′ ≤ 2.** Then every row of M is constant or equal to one of at most two non-constant rows. Suppose some new column T created a copy of F on rows X. Restricted to the four old columns of that copy, the three rows of X are distinct and non-constant. (Deleting any one column of F leaves three distinct non-constant rows.) That needs three different non-constant row types, but M has at most two. So no new column creates F. Saturation would then force M to contain all 2ⁿ ≥ 8 columns, which contradicts m ≤ 6.

**Case n′ ≥ 3.** This is excluded by Step 3.

So sat(n, F) ≥ 7 for every n ≥ 3. Together with Step 1, sat(n, F) = 7 for every n ≥ 7. For n = 6 the value 7 is the paper's own Theorem 4.11; Lean covers n ≥ 7.

## Step 3: the finite step

**Claim.** For m ≤ 6, there is no simple F-free m-column matrix with at least 3 rows, all distinct and non-constant, that passes both of these saturation tests:

- **(E) empty test.** Either the empty column is a column, or adding it creates F.
- **(Flip test).** For every row v and column j, the column S_j with its entry in row v flipped is either already a column, or adding it creates F. If it creates F, the copy must use row v, since otherwise column j itself would already supply the missing pattern.

Every F-saturated matrix passes both tests. So the Claim finishes Step 2.

For m ≤ 2 there are at most 2 distinct non-constant rows, so there is nothing to check. Rows are vectors in {0,1}^m, so the question is about subsets R of the 2^m − 2 non-constant vectors. These checks were run:

| Columns m | SAT solver (`lemB.py m flip,empty`) | Brute force, no solver (`brute.c`) |
|---|---|---|
| 3 | unsatisfiable | all 64 F-free sets, none passes |
| 4 | unsatisfiable | all 16,384 F-free sets, none passes |
| 5 | unsatisfiable (flip test alone suffices) | all 265,289,728 F-free sets, none passes |
| 6 | unsatisfiable (needs flip and empty tests) | too many sets to enumerate |

A second SAT encoding (`rows2.py`) uses the flip test in the outer search and a complete saturation check by a second SAT call. For m = 6 it finds exactly 27 row sets that pass the flip test: 12 copies of one 10-row set and 15 copies of one 8-row set, up to permuting columns. None of them is saturated, which agrees with the line above. As a sanity check of the encodings, the same programs with m = 7 do find saturated matrices, such as M₇. This matches sat = 7.

**The proof used in Lean.** This follows a branching search (`branch_search.cpp`).

- **Empty-column case, by hand.** See the next paragraph. In Lean, the three rows that the counting argument needs come from saturation of the original matrix: any column not in M creates F, so there is a triple of rows on which the columns of M show four of the five patterns of P.
- **No empty column.** The empty test gives three rows whose traces include 110, 101, 011 and 111 but not 000. Relabel the columns so that these four traces sit in columns 0 to 3. That leaves 1, 7 and 49 starting triples for 4, 5 and 6 columns; with 3 columns there are none. From each start, repeatedly pick a flip condition (v, j). Either a "twin" column k exists, and then every other row agrees on columns j and k, or two more rows a, b form a witness. Branch on these options, and discard any candidate row that would complete a copy of F. Every branch dies. The search has 351 nodes in total and never holds more than 5 rows.

The search is a computable Lean function (`Dpt/Check.lean`). Its soundness is proved in `Dpt/Sound.lean`: the children of a node cover every way a valid row set can satisfy the chosen flip condition, and pruning never removes a row of a valid set. The relabelling of columns is proved in `Dpt/Codes.lean`, the case split in `Dpt/Reduce.lean`, and the run itself in `Dpt/Certs.lean` (57 kernel checks, about 4 minutes). `gen_certificates.cpp` produced the branching choices that the checker follows. A wrong choice would only make the check fail, never succeed.

**Hand proof of part of the Claim.** Suppose the empty column is a column. The flip test at (v, empty column) asks about the singleton {v}. Its trace on any triple through v is 100, which is not in P, so it can never create F. Hence every singleton {v} must be a column, and m ≥ n′ + 1. On any triple, the empty column and the singletons supply only 000 and patterns outside P. So creating F would need at least three further columns, giving m ≥ n′ + 4 ≥ 7. This contradicts m ≤ 6. The remaining case (no empty column) is the one we only have by computer.

## What is proved, computed and open

- **Proved by hand:** the upper-bound duplication lemma, the row-deletion lemma, the case n′ ≤ 2, and the empty-column case of Step 3.
- **Computed:** saturation of M₇ (and of M_n for n ≤ 12), and Step 3 for 3 to 6 columns by SAT solver, with an independent brute force for 3 to 5 columns.
- **Lean (complete):** all of the above. The upper bound is proved directly for the matrices M_n (M₇ with row 0 copied), using three kernel-checked facts about M₇: it is F-free, it is saturated, and no two of its columns differ only in row 0. The lower bound is proved for every n ≥ 3, by passing from M to the set of codes of its non-constant rows; this replaces the row-deletion argument.
- **Same paper, not attempted here:** Conjecture 4.14 (sat(n, T₃^{≤2}) = 10 for n ≥ 7). The row-deletion lemma applies there too, but sat(3, T₃^{≤2}) = 7 < 10, so the reduction needs an extra lifting argument. Conjecture 4.16 is proved in [a separate folder](../dpt-saturation-conjecture-4-16/writeup.md).

## Earlier claims

We found no earlier proof. Searched on 28 December 2026:

- GitHub issues: arXiv id, author names, topic words.
- GitHub repository READMEs and code (`"minimum saturated matrices"`, `"saturated matrices"`).
- Z. He's catalogue, AccelerateHumanity CANDIDATES.md, MathNotSlop README.
- DataCite.
- The six papers that OpenAlex lists as citing the source. The text of five was searched: Saturating Sperner families, Fulek–Keszegh, Geneson (permutation-matrix saturation), ordered-graph saturation and continuous Turán numbers. They cite the paper as background and say nothing on this conjecture. The sixth, the survey of saturated graphs by Faudree, Faudree and Schmitt ([DS19](https://doi.org/10.37236/41)), was read only in part. The part read names the paper once, for the definition of saturated matrices, and refers the reader to it.

## Lean files

`lean/` is a Lake project (Lean 4.36.0, Mathlib v4.36.0). Build it with `lake exe cache get && lake build`, which takes about 6 minutes, most of it in `Certs.lean`. The files:

- `Main.lean`: M₇, the upper bound, and `conjecture_4_12` and `sat_eq_seven` (n ≥ 7).
- `Matrix.lean`: the paper's definitions (`Contains`, `Saturated`), the pattern lemma, the transfer to row codes, and the lower bound.
- `Reduce.lean`: the empty-column case and the relabelling to canonical starting triples.
- `Codes.lean`: bit codes and relabelling of coordinates.
- `Sound.lean`: soundness of the search.
- `Check.lean`, `Certs.lean`, `Finite.lean`: the search, its kernel runs, and the combined finite step.

`lake env lean Check.lean` prints the axioms used by both theorems; `axioms_output.txt` records them.

## Other files

- `upper.py`: M₇, the duplication-lemma hypothesis, and saturation of M_n for n = 7..12.
- `lemB.py`, `tests.py`: SAT check of Step 3 (flip and empty tests).
- `branch_search.cpp`: the branching search on which the Lean proof is modelled (`g++ -O2 branch_search.cpp`).
- `rows2.py`: second SAT encoding with a complete saturation check.
- `brute.c`: brute force without a solver for m ≤ 5 (`gcc -O2 brute.c -o brute; ./brute 5`; about 3.5 minutes).
- `check_output.txt`, `brute5_output.txt`: outputs.
