# Bishop graphs on four-row boards have representation number 3

**AI-assisted proof (Claude)**

## The question

For definitions see Kitaev and Pyatkin, *On the representation number of chessboard graphs* (Acta Informatica 2026; arXiv 2609.22311). The *representation number* R(G) is the least k for which there is a word containing each vertex exactly k times, in which two vertices alternate exactly when they are adjacent. In the bishop graph Bishop_{m,n}, two squares of the m×n board are adjacent when they lie on a common diagonal.

The authors showed R(Bishop_{4,n}) ≥ 3 for n ≥ 4, and listed Bishop_{m,n} for n ≥ m ≥ 4 as open (Section 3; open-problem catalogue Q3062). An unreviewed GitHub write-up (RyGuy108/conjecture-lab, December 2026) gives ⌊m/2⌋ + 1 ≤ R(Bishop_{m,n}) ≤ ⌊(m+n)/2⌋. For m = 4 that leaves 3 ≤ R ≤ ⌊(4+n)/2⌋, which grows with n.

## Result

**Theorem.** R(Bishop_{4,n}) = 3 for every n ≥ 4.

The lower bound is the authors'. The upper bound is new.

## Proof

**Splitting by colour.** A bishop never changes colour, so Bishop_{m,n} is the disjoint union of its white part and its black part. If w₁ and w₂ are 3-uniform words representing the two parts, then w₁w₂ represents the whole graph. Two letters from different parts appear as xxx…yyy, so they do not alternate. So it suffices to represent each colour class.

**Column insertion with a window.** A bishop move on four rows spans at most three columns. We build the word for one colour class column by column, using a finite certificate (`cert_m4.json`). The method extends the one used for king graphs (see the king-graph write-up). The certificate consists of:
- for each of two states (the parity of the oldest column), an order P_s of the occurrences in a window of four consecutive columns;
- a set T_s of *tight* pairs, which are pattern-consecutive occurrences promised to be adjacent in the whole word;
- a merge pattern M_s. M_s places the 3 occurrences of each vertex of the next column among the window's occurrences and among *markers*. There is one marker after each window occurrence, and it is active unless the gap after that occurrence is tight. An active marker stands for unknown letters of older columns.

The certificate satisfies the following conditions:
1. Each window pattern represents the bishop graph on its four columns. In M_s, each new vertex alternates with a window vertex, or with another new vertex, exactly when they are adjacent.
2. *Locality.* Every new vertex has two consecutive occurrences with no active marker between them.
3. *Propagation.* Dropping the oldest window column from M_s gives exactly the pattern P_{s+1}. Every pair in T_{s+1} is consecutive there, with no occurrence and no active marker between.

New occurrences are inserted as M_s places them: immediately after an old occurrence, or immediately before the next old occurrence when an active marker separates them. The induction is the same as for king graphs:
- relations among existing letters never change;
- condition 1 makes all adjacencies inside the window correct;
- condition 2 means that some interval between consecutive occurrences of a new letter contains only window letters, so no letter from a column five or more back can alternate with it;
- condition 3 restores the invariants for the next step.

The base case is the first four columns, written as P_s, where every gap is really adjacent. Both colour classes are covered, because they correspond to starting in state 0 or state 1. ∎

## Checks

- `find_certificate.py 4 4 2 bishopW cert_m4.json` finds the certificate by SAT (CaDiCaL via PySAT).
- `verify.py` is separate from the SAT encoding. It checks conditions 1–3 directly from the certificate. It also builds both colour-class words by literal insertion, asserts the tight-pair invariant at every step, concatenates the two words, and confirms by brute force that the result is a 3-uniform word representing Bishop_{4,n}. This passes for n = 4, …, 10.

## Five rows and beyond

- **m = 5.** Direct SAT search finds 3-uniform words for Bishop_{5,n} with n = 5, 6, 7, 8, 10 and 12. But no insertion certificate has been found with windows up to six columns and up to four states. So R(Bishop_{5,n}) = 3 for these n only, and the general five-row case remains open.
- **m = 6.** SAT shows Bishop_{6,6} has no 3-uniform word, so R(Bishop_{6,6}) ≥ 4. This matches the ⌊m/2⌋ + 1 lower bound.

## Prior art

**Claimed earlier.** [muhammadsqlan/math-with-ai](https://github.com/muhammadsqlan/math-with-ai/tree/main/results/1503) (6 December 2026) gives the same result, representation number 3 for every 4 × n board with n ≥ 4, with an explicit word. Its text is marked as a private review draft. We read the proof and found no gap, and our own computer check of its word agrees for 4 ≤ n ≤ 30. It mentions a Lean proof, which is not in the folder. The construction here was found separately and is checked in Lean.

Checked 2026-12-26:
- The catalogue lists the question as open.
- RyGuy108/conjecture-lab has only the bounds quoted above for bishop graphs. It settles the rook graphs, and bounds the knight graphs.
- The DeepMind Lean formalization of the paper and GitHub code search show nothing else.

## Lean check

File: [BishopGraphs.lean](BishopGraphs.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean BishopGraphs.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** the whole theorem. `bishop_repNumber` says that the bishop graph on a 4 × n board has representation number 3 for every n ≥ 4. The certificate is checked in Lean's kernel.
- **Assumed:** nothing beyond Mathlib.
- **By hand only:** nothing in the theorem. The remarks on five or more rows rest on computer searches.
