# Representation number of king graphs with at most sixteen rows

**AI-assisted proof (Claude)**

## The question

A graph G is *k-representable* if there is a word in which each vertex occurs exactly k times, and two distinct vertices x and y alternate in the word (…x…y…x…y… or …y…x…y…x…) exactly when xy is an edge. The *representation number* R(G) is the least such k.

The king graph King_{m,n} has the m×n board as its vertex set. Two squares are adjacent when they are at Chebyshev distance 1.

Kitaev and Pyatkin, *On the representation number of chessboard graphs* (Acta Informatica 2026; arXiv 2609.22311), proved that R(King_{3,n}) = R(King_{4,n}) = 3 for n ≥ 3. They left open the value of R(King_{m,n}) for n ≥ m ≥ 5, saying it is "conceivable" that it is 3 (Section 3; open-problem catalogue Q3060).

## Result

**Theorem.** R(King_{m,n}) = 3 whenever 3 ≤ m ≤ 16 and n ≥ 3. By symmetry, the same holds whenever 3 ≤ min(m, n) ≤ 16.

The lower bound is the authors' own. King_{3,3} is an induced subgraph, and it has R(King_{3,3}) ≥ 3 by their Lemma 2. Hence R ≥ 3. The new content is the upper bound for m = 5, …, 16 and every n. For m = 15 it follows from m = 16: King_{15,n} is King_{16,n} with one outer row removed, and deleting that row's letters from a 3-uniform word for King_{16,n} leaves a 3-uniform word for King_{15,n}. The method also reproduces m = 3 and 4.

## Method: column insertion with a finite certificate

We generalise the authors' layer-by-layer proof for four rows. For a fixed m, we build a 3-uniform word Y_n for King_{m,n} from Y_{n−1} by inserting the 3m occurrences of the new column n−1. A finite *certificate* specifies the following:

- Two 3-uniform words A and B on the rows {0, …, m−1}, each representing the path P_m. Columns alternate between them: column c is read as A when c is even and as B when c is odd.
- A set T_A of *tight* pairs of A, and a set T_B of tight pairs of B. A tight pair is two occurrences that are consecutive in the column word and promised to be adjacent in the whole word.
- Two *merge patterns*. M1 inserts a B-column after an A-column, and M2 inserts an A-column after a B-column. Each is a total order on
  - the 3m old-column occurrences,
  - the 3m new-column occurrences,
  - one *marker* after each old occurrence, plus one start marker before the first.
  
  A marker after an old occurrence p is *active* unless the gap after p is tight. An active marker stands for the unknown letters of earlier columns that may lie in that gap.

**Placement rule.** A new occurrence that the pattern puts after old occurrence p and before p's active marker is inserted immediately after p. One that comes after the active marker is inserted immediately before the next old occurrence. One before or after everything goes at the start or the end of the word. Occurrences in the same slot keep the pattern's order.

**Conditions the certificate satisfies** (found by SAT, and checked again directly by `check_certificate.py`):

1. A and B represent P_m. In each merge pattern, restricted to the old and new columns, a new-column row r alternates with an old-column row s exactly when |r − s| ≤ 1.
2. *Locality.* Every new letter has two consecutive occurrences with no active marker between them.
3. *Tightness propagates.* Each pair in T_B (for M1), or in T_A (for M2), is consecutive in the new column word, with no old occurrence and no active marker between. In addition, the tight set M2 produces contains T_A.

**Why this proves the theorem for every n.** The proof is by induction on the number of columns. The invariants are:
- (I1) column c reads as A or B;
- (I2) every claimed tight pair of the last column is adjacent in Y_n;
- (I3) Y_n represents King_{m,n}.

For the base case, column 0 is the word A, and all its gaps are adjacent.

For the step, insertion never changes the relative order of existing occurrences. So every relation among earlier vertices is unchanged. Conditions 1 and 3 hold by construction. By (I2) and the placement rule, the pattern gives the exact relative order of the last two columns. So condition 1 makes the adjacencies between columns c−1 and c correct.

Now let y be a new letter, and choose the consecutive occurrences given by condition 2. No active marker lies between them, so between them in Y_n there are only letters of columns c−1 and c: any old gap crossed is tight, and (I2) makes it a real adjacency. So no letter z from a column ≤ c−2 occurs in that interval, and z and y cannot alternate. That is correct, because they are not adjacent in the king graph.

Finally, condition 3 together with the placement rule gives (I2) for the new column. Treating an actually adjacent gap as non-tight is harmless, since both sub-slots then coincide in the right order. ∎

The certificates are `cert_m3.json` … `cert_m14.json` and `cert_m16.json`. They are explicit lists of A, B, T_A, T_B, M1 and M2. There is no separate certificate for m = 15, because that case follows from m = 16.

## Checks

- `find_certificate.py m` encodes conditions 1–3 as a SAT problem (CaDiCaL via PySAT) and writes `cert_m{m}.json`.
- `check_certificate.py` reads each certificate and checks conditions 1–3 directly, without the SAT encoding. All certificates (m = 3, …, 14 and m = 16) pass.
- `verify.py` is written separately from the SAT encoding. It reads each certificate, builds Y_n by literal insertion, and asserts at every step that the claimed tight pairs are adjacent. It then checks by brute force that Y_n is 3-uniform and represents King_{m,n}, comparing all vertex pairs. It passes for every m = 3, …, 14 and m = 16, with n up to 9 for m ≤ 8, up to 8 for m = 9 and 10, up to 7 for m = 11 and 12, up to 6 for m = 13, up to 5 for m = 14, and up to 6 for m = 16.
- A separate unstructured SAT search also found 3-representations of King_{5,5}, King_{6,6} and King_{7,7} directly.

## What is still open

The general case, with both sides at least 17, is still open. Certificates are found in minutes for each m tried, which suggests R(King_{m,n}) = 3 for all m, n ≥ 3. But no uniform pattern in m has been found. Several regularity assumptions are all unsatisfiable:
- column words that are translation-invariant in the row index;
- the authors' diagonal word, used for every column;
- certificates that are doubly periodic.

So a proof for all m will need a different idea.

## Prior art

Checked 2026-12-26:
- The open-problem catalogue lists the question as open (checked 2026-10-08).
- The DeepMind Lean formalization of the paper (google-deepmind/formal-papers-2026) covers only the paper's proved statements.
- GitHub code search (including the large AI-proof repositories) and Zenodo found nothing on king graphs beyond four rows.

## Lean check

File: [KingGraphs.lean](KingGraphs.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean KingGraphs.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** the whole theorem. `king_repNumber` says that the king graph on an m × n board has representation number 3 whenever 3 ≤ min(m, n) ≤ 16. The certificates are checked in Lean's kernel.
- **Assumed:** nothing beyond Mathlib.
- **By hand only:** nothing in the theorem.
