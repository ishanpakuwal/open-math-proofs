# Irreducible bicrucial permutations of a third length

**AI-assisted proof (Claude)**

## The question

Avgustinovich, Kitaev and Taranenko, *On five types of crucial permutations with respect to monotone patterns*, arXiv:2206.12499 (Electronic Journal of Combinatorics 30(1) (2023), P1.40), Section 9:

> **Problem 2.** Can we argue that for k > ℓ the only irreducible (k, ℓ)-bicrucial permutations are of length k + 2ℓ − 5 and 2k + ℓ − 5? (See Remark 23 and the proof of Theorem 20.) Or do such permutations exist of other lengths?

Definitions from the paper:
- A permutation is *(k, ℓ)-bicrucial* if it avoids 12…k and ℓ…21, but every extension by one new element at the right end, and every extension at the left end, contains 12…k or ℓ…21.
- A bicrucial permutation is *irreducible* if deleting any one entry, and reducing what is left, never gives a (k, ℓ)-bicrucial permutation.

## Answer

**Other lengths occur.** For (k, ℓ) = (5, 4), the two lengths named in Problem 2 are k + 2ℓ − 5 = 8 and 2k + ℓ − 5 = 9. The maximal length is (k−1)(ℓ−1) = 12. There are irreducible (5, 4)-bicrucial permutations of length **10**, for example

σ = 6 10 4 7 8 9 1 2 3 5.

## Checking the example by hand

- **No 12345.** The increasing subsequences of length 4 are 6 7 8 9, 4 7 8 9 and 1 2 3 5. None of them extends: every entry after 9 is smaller than 9, and no entry before 1 is smaller than 1.
- **No 4321.** σ splits into three increasing runs, 6 10 | 4 7 8 9 | 1 2 3 5. A decreasing subsequence takes at most one entry from each run, so its length is at most 3.
- **Right extensions.** Append a new last entry v. If v > 5, then 1 2 3 5 v is an increasing subsequence of length 5. If v < 5, then 10 9 5 v is a decreasing subsequence of length 4.
- **Left extensions.** Prepend a new first entry v. If v < 6, then v 6 7 8 9 is increasing of length 5. If v > 6, then v 6 4 1 is decreasing of length 4.

So σ is (5, 4)-bicrucial.

- **Irreducible.** Deleting any one of the ten entries gives a permutation that is not (5, 4)-bicrucial. `verify_example.py` checks this straight from the definitions: it lists every subsequence, and uses no RSK and no shortcut. It checks a second example, 4 1 6 3 2 8 5 10 9 7, the same way. The output is in `verify_output.txt`.

## Full counts for (5, 4)

`count_irreducible.py` lists every permutation of length up to 12 that avoids 12345 and 4321. It tests bicruciality and irreducibility for each one. The output is in `count_output_5_4.txt`.

| length n | avoiders | bicrucial | irreducible |
|---|---|---|---|
| 8 = k+2ℓ−5 | 9,996 | 56 | 56 |
| 9 = 2k+ℓ−5 | 37,044 | 1,092 | 84 |
| **10** | 107,604 | 19,362 | **8,568** |
| 11 | 213,444 | 111,804 | 0 |
| 12 (maximal) | 213,444 | 213,444 | 0 |

The two independent checks agree: both find 84 at length 9 and 8,568 at length 10.

For ℓ = 3 the two lengths in Problem 2 are k+1, the minimal length, and 2k−2, the maximal length. The counts for (4,3), (5,3) and (6,3) in `count_output_l3.txt` show irreducible permutations only at those two lengths. So the guess in Problem 2 holds for ℓ = 3 at these sizes, and the first exception appears at ℓ = 4.

## Status

- **Proved:** irreducible (5, 4)-bicrucial permutations of length 10 exist, which answers the second half of Problem 2. The example can be checked by hand, as above, apart from irreducibility, which the computer checks.
- **Computed:** the full (5, 4) table and the ℓ = 3 tables above.
- **Open:** which lengths occur in general, for example whether every length from k + 2ℓ − 5 to (k−1)(ℓ−1) − 2 occurs when k > ℓ ≥ 4.
- **Prior work:** the follow-up paper arXiv:2208.13469 counts minimal and next-minimal crucial permutations, and we saw no treatment of irreducible ones there. GitHub code search for "bicrucial" found no claim. Lean: see "Lean check" at the end.

## Lean check

File: [Bicrucial.lean](Bicrucial.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean Bicrucial.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** `problem_2`: 6 10 4 7 8 9 1 2 3 5 is an irreducible (5, 4)-bicrucial permutation, and its length 10 is neither of the two lengths in the question. The second example, 4 1 6 3 2 8 5 10 9 7, is checked as well. Both are checked by direct computation from the definitions.
- **Assumed:** Nothing beyond Mathlib.
- **By hand only:** the tables of counts, which come from the scripts.
