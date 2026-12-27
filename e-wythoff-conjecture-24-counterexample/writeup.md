# Ho's Conjecture 24 for E-Wythoff is false

**AI-assisted proof (Claude)**

## Source

Nhan Bao Ho, *Two variants of Wythoff's game preserving its P-positions*, arXiv:1202.3186 (v4, March 2012), Section 3.

E-Wythoff is played with two piles. A move is one of:

- take any positive number of tokens from one pile;
- take the same positive number from both piles;
- take k ≥ 1 tokens from the smaller pile and l tokens from the larger pile, where 1 ≤ l < k. When the piles are equal, either pile counts as the smaller one.

G_E(a, b) is the Sprague–Grundy value of the position (a, b). The paper proves that the P-positions are those of Wythoff's game. It ends Section 3 with three conjectures:

- **Conjecture 23.** If r ≥ 0 and a ≥ 2r, then G_E(a, a + r) = 2a + r, except G_E(2, 2) = 3.
- **Conjecture 24.** If a ≥ 4 and 2 ≤ r ≤ a + 1, then G_E(a, 3a + r) = 4a + r − 1.
- **Conjecture 25.** For every a, the sequence G_E(a, i), i ≥ 0, is additively periodic.

## Result

**Conjecture 24 is false.** Its smallest counterexample is a = 35, r = 2:

G_E(35, 107) = 56, whereas the conjecture predicts 4·35 + 2 − 1 = 141.

The conjecture holds for every a from 4 to 34 (all r from 2 to a + 1). Beyond that it fails often. The next failures are (a, r) = (39, 2), (43, 2), (44, 2), (46, 2), (46, 3), (46, 4), (47, 2), (48, 2), (48, 3), and so on. Among all pairs with 4 ≤ a and 4a + 1 < 400, it fails for 387 of the 4,944 pairs.

## How this was found and checked (computed)

The values were computed straight from the definition, as the mex over all moves. Two independent programs were used:

- `check.py` fills the table in order of increasing a + b.
- `check.c` fills it row by row up to 400 × 400, using the symmetry G_E(a, b) = G_E(b, a).

Both programs agree with the paper's Table 2 (all a, b ≤ 9) and with the paper's formula for G_E(2, a) (its Lemma 20). Both find the same first failure, G_E(35, 107) = 56. Outputs: `check_py_output.txt` and `check_c_output.txt`.

The counterexample comes from a finite computation. It is a computer check, not a hand proof. It uses no assumption beyond the rules of the game as the paper defines them.

## The other two conjectures (computed, not proved)

- **Conjecture 23** holds for all a + r < 400 (both programs). The paper's Theorem 22 gives the upper bound G_E(a, b) ≤ a + b (every option has a smaller coordinate sum). Conjecture 23 therefore says that the positions near the diagonal reach this upper bound. Row and column moves alone are not enough to show this, because their value sets overlap for every a ≥ 3. The proof would have to use the extra diagonal-type moves, and we did not find one.
- **Conjecture 25** agrees with the data for the rows we tested. Rows a = 0 to 10 are additively periodic up to i = 20,000, with periods 1, 3, 3, 3, 9, 9, 45, 45, 45, 270 and 270. Their preperiods grow to 865 at a = 10. For rows 11 and 12, no period of at most 400 shows up below 20,000. That is a limit of the search, not evidence against the conjecture.

## Earlier claims

We searched GitHub (code and repository search on the arXiv number and on "E-Wythoff"), the 10m-u open-problems catalog and the kolinhuang0427 results list. We also ran web searches. We found no earlier report that Conjecture 24 fails. Later papers on Wythoff variants that we found prove other conjectures: Fraenkel and Ho's invariance conjectures in arXiv:1507.04665, and R-Wythoff values in EJC 22(2) P13, which we could not open. Neither appears to address E-Wythoff Conjecture 24.

## Files

- `check.py`: computes the table in Python and tests Conjectures 23 and 24.
- `check.c`: an independent C version, 400 × 400.
- `check_py_output.txt` and `check_c_output.txt`: the outputs of the two programs.

## Lean check

`EWythoff.lean` (Lean 4.36.0, Mathlib v4.36.0) proves the counterexample with only Lean's standard axioms. It has no `sorry` and no `native_decide`. The whole file compiles in about a minute.

- **Checked.** The game is defined literally: `Move` lists the moves of Section 3, and `G` is the least value that no move reaches.
- **Checked.** `G_35_107` proves G_E(35, 107) = 56, and `not_conjecture24` proves that Conjecture 24 is false.
- **Checked.** `conjecture24_below_35` proves that the conjecture holds for every a from 4 to 34 and every r from 2 to a + 1, so a = 35 is the smallest counterexample.
- **Checked.** `table2_correct` proves that the values agree with the paper's Table 2.
- **How the proof works.** A general theorem, proved for all positions, shows that a row-by-row table equals G. The table keeps, for each position, bit masks of the values reachable by each kind of move. The Lean kernel then evaluates that table (`decide +kernel`).
- **Assumed:** nothing.
- **By hand or by script only:** the counts of failures beyond a = 35, and the computations for Conjectures 23 and 25.
