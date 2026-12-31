# Knuth's question on {1,2k}-leaper tours of (2k+1)-row boards: the answer is 12k

**AI-assisted proof (Claude)**

## Question

D. E. Knuth, *Leaper graphs*, Math. Gazette 78 (1994) 274–297, [arXiv:math/9411240](https://arxiv.org/abs/math/9411240), final section:

> What is the smallest n for which {1, 2k}-leapers can make a Hamiltonian circuit of a (2k+1)×n board? The proof of Theorem 7 shows that such circuits have an intriguing structure. When k = 1, the answer is 10 (see Bergholt [13]), but for larger values of k it appears likely that the answer is 12k. This conjecture is true, at any rate, when k = 2; also n ≥ 36 is necessary when k = 3.

N. Beluhov, *Leaper Tours*, Advances in Combinatorics 2022:4 ([arXiv:2104.13017](https://arxiv.org/abs/2104.13017)), Section 10, restates the conjecture as open ("n = 6q when q ≥ 4", with q = 2k). The known bound was n ≥ 4q + 2 = 8k + 2, from Knuth's proof of his Theorem 7; Knuth also states, without a published proof, that the answer is 24 for k = 2 and that n ≥ 36 is needed for k = 3.

## Result

**Theorem.** For every k ≥ 2, the smallest n for which a {1,2k}-leaper has a Hamiltonian circuit on a (2k+1)×n board is n = 12k. So Knuth's conjecture is true.

**Theorem B (by-product).** If a {1,2k}-leaper (k ≥ 2) has a Hamiltonian circuit on a (2k+1)×n board with n < 4k(k+1), then n is a multiple of 4k.

All parts are proved here: a counting lemma, an explicit construction, and, for the single case n = 8k (which Knuth also excluded), a component lemma plus a finite transfer-automaton check. The n = 8k part reproves Knuth's case by a different method. The whole theorem is checked in Lean 4 (see the Lean section). No earlier proof was found, but one possibly relevant paper is unread (see Earlier claims).

## Setting

Put q = 2k. Cells are (x, y) with 0 ≤ x < n and 0 ≤ y ≤ q. A leaper move is

- an **A-move** (x, 0) – (x ± 1, q), between the two end rows, or
- a **B-move** (x, y) – (x ± q, y ± 1).

A-moves are the only (1, q) moves, because the board has only q + 1 rows. The graph is bipartite (x + y changes parity), so n must be even, since the board has an odd number of cells when n is odd.

Write x = tq + c with 0 ≤ c < q. Call c the *class* and t the *block*; class c has T_c = |{x < n : x ≡ c mod q}| blocks. B-moves keep c and change t and y by ±1 each, so they keep the parity of t + y. Hence the B-move graph splits into 2q components H(c, ε) = {(x, y) : x ≡ c, t + y ≡ ε (mod 2)}. Each component is a diagonal grid, and A-moves join only cells in rows 0 and q.

## Lower bound

**Counting lemma.** Suppose a Hamiltonian circuit exists. Then every component H satisfies P(H) := E(H) − O(H) ≥ 1, where E(H) and O(H) count the cells of H in even and odd rows.

*Proof.* The circuit leaves H only through A-moves, which start in rows 0 and q. Both rows are even, since q is even. So the circuit meets H in vertex-disjoint paths whose two ends lie in even rows. The circuit is not contained in H, because H is not the whole board. Along a path the row parity alternates (each B-move changes y by 1), so each path has exactly one more even-row cell than odd-row cells; a single cell in an end row counts as a path too. Summing over the paths gives E(H) − O(H) = (number of paths) ≥ 1. ∎

**Computing P.** In block t, the cells of H(c, ε) are the rows y ≡ ε − t (mod 2). That gives k + 1 even rows when ε − t is even and k odd rows when it is odd. Hence:

- if T_c is even, P = T_c/2 for both components of class c;
- if T_c is odd, the two components have P = (T_c + 1)/2 + k and P = (T_c − 1)/2 − k.

So **an odd T_c needs T_c ≥ 2k + 3.**

Write n = aq + b with 0 ≤ b < q, so T_c ∈ {a, a + 1}. If b ≠ 0, one of a, a + 1 is odd. If b = 0 and a is odd, every T_c is odd. Hence:

- **Theorem B.** If n < 4k(k+1), then a + 1 ≤ 2k + 2, so no odd T_c is large enough. Therefore b = 0 and a is even, i.e. 4k | n.
- **n < 12k.** Here a ≤ 5 < 2k + 3 when k ≥ 2, so only n = 4k and n = 8k remain.

**n = 4k.** Every class has T = 2, and each component is a single zigzag path with one cell in row 0 and one in row q. In class 0 these are (0, 0), (0, q) and (q, 0), (q, q). The first component, H(0, 0), contains (0, 0) and (0, q). Their only A-neighbours, (1, q) and (1, 0), both lie in H(1, 0). That component also has P = 1, so it has exactly two A-incidences. Both are used by H(0, 0), so H(0, 0) ∪ H(1, 0) closes into a cycle of fewer than all the cells. Contradiction.

**n = 8k.** Knuth excluded this case by a forced chase in the proof of his Theorem 7. Here is a different proof. Every class has T = 4 and every component has P = 2.

*Component lemma.* Consider H(c, 1), whose block-0 cells are in odd rows. Its cells in block 0 and block 3 that lie in middle rows have only two neighbours, so both edges are forced. This gives two zigzag paths:

- Z: (1,0)–(0,1)–(1,2)–…–(0,q−1)–(1,q). It saturates (1, y) for 2 ≤ y ≤ q−2.
- W: (2,1)–(3,2)–…–(3,q−2)–(2,q−1). It saturates (2, y) for 3 ≤ y ≤ q−3.

(Coordinates are (block, row).) The only undecided B-edges are (1,0)–(2,1), (2,1)–(3,0), (1,q)–(2,q−1) and (2,q−1)–(3,q). The cell (2,1) takes exactly one of its two, and so does (2,q−1). Taking both edges to Z closes Z ∪ W into a cycle. The other three choices give the A-demands below, listed as (number of A-edges at (1,0), (1,q), (3,0), (3,q)), with the two paths:

| A-demands | paths |
|---|---|
| (0, 1, 2, 1) | (1,q)–…–(3,q), and (3,0) alone |
| (1, 0, 1, 2) | (1,0)–…–(3,0), and (3,q) alone |
| (1, 1, 1, 1) | (1,0)–…–(1,q), and (3,0)–…–(3,q) |

H(c, 0) is the mirror image. Its demands at ((0,0), (0,q), (2,0), (2,q)) are (1,1,1,1) with paths (0,0)–(0,q) and (2,0)–(2,q); (2,1,0,1) with (0,0) alone and (0,q)–(2,q); and (1,2,1,0) with (0,q) alone and (0,0)–(2,0).

The lemma holds for every k ≥ 2. [complemma.py](scripts/complemma.py) confirms by brute force for q = 4, 6, 8 that these are the only path covers of a component.

*Transfer automaton.* With the components reduced to these options, a Hamiltonian circuit is a choice of options for each class and of A-edges between consecutive classes. The cut between class c and c + 1 has 8 possible A-edges, and the circuit must close up through the wrap edges from class q − 1, block t, to class 0, block t + 1. This is a finite automaton over the classes, with states (A-edges used at the current cut, pairing of open path ends).

[auto8k.py](scripts/auto8k.py) (and a second, generic implementation, [gen_auto.py](scripts/gen_auto.py), which takes the component options from brute force) compute the reachable state sets after 0, 1, 2, … middle classes. The sets repeat with period 4 (S₆ = S₂), and no state accepts for any even q ≥ 4. The automaton does accept for an odd number of classes (q = 3, 7, 11, …), so the evenness of q = 2k is genuinely used. Hence there is no circuit for n = 8k, for every k ≥ 2.

As a test of the automaton code, the same program run on the 12k board (T = 6 blocks, options again from brute force) accepts at q = 4. That matches the known circuit at n = 24 (k = 2). Run on the knight's 3×8 and 3×12 boards (q = 2), it rejects 3×8 and accepts 3×12, which also match the known answers.

[lower_bound_check.py](scripts/lower_bound_check.py) recomputes P for every component and every even n < 12k, for k ≤ 12. Only n = 4k and n = 8k survive the counting lemma.

## Construction at n = 12k

[template.json](scripts/template.json) (checked by [construct.py](scripts/construct.py)) lists, for each cell, its two circuit neighbours as move codes. The codes are 7, 1, 9, 3 for (x − q, y − 1), (x − q, y + 1), (x + q, y − 1), (x + q, y + 1), and L, R for (x − 1, q − y), (x + 1, q − y). Rows are listed bottom to top (0 to q); columns are the blocks t = 0, …, 5; "bulk" stands for every row from 3 to q − 3.

| row \ block | class 0: 0 1 2 3 4 5 | classes 1..q−2: 0 1 2 3 4 5 | class q−1: 0 1 2 3 4 5 |
|---|---|---|---|
| 0 | 3R 13 3R 3R 3L LR | LR 13 3R 3R 13 LR | LR 1R 3R 1R 13 1L |
| 1 | 39 17 37 17 37 17 | 39 13 37 79 37 17 | 39 13 39 79 39 17 |
| 2 | 39 17 39 17 39 17 | 39 17 37 17 39 17 | 39 17 37 17 39 17 |
| bulk | 39 17 39 17 39 17 | 39 17 39 17 39 17 | 39 17 39 17 39 17 |
| q−2 | 39 17 39 17 39 17 | 39 17 39 37 39 17 | 39 17 39 17 39 17 |
| q−1 | 39 17 39 17 39 17 | 39 37 13 37 79 17 | 39 17 19 17 39 17 |
| q | 9R 7L 9L 7L 9L 7R | LR 79 7L 7L 79 LR | 9L 79 9L LR 9R 7L |

(For k = 3 the bulk is the single row 3.)

**Claim.** For every k ≥ 3 these rules define a Hamiltonian circuit of the (2k+1)×12k board.

*Why it holds for every k.*

1. In the bulk rows every cell in an even block uses 9 and 3 and every cell in an odd block uses 7 and 1. So within each class, the bulk is covered by vertical zigzag strands, each confined to a pair of blocks (2s, 2s + 1). Each strand runs from row 2 to row q − 2 and ends in the other block of its pair, because it crosses q − 4 rows and q − 4 is even. Contracting the strands gives a graph whose only dependence on k is the number q − 2 of identical middle classes.
2. A middle class meets its two neighbours through six A-edges on each side. Inside the class the six left ports are joined to the six right ports by paths, with no U-turns, at blocks (t, y) as follows: (0,0)–(0,0), (5,0)–(5,0), (5,q)–(5,q), (0,q)–(0,q), (3,q)–(3,0), (2,q)–(2,0).
3. Composing this with the A-edges, which reflect y ↦ q − y, gives a permutation of the six strands with two 2-cycles and two fixed points. Its square is the identity. The number of middle classes, q − 2, is even, so the connectivity of the whole 2-regular graph is the same for every k ≥ 3. That connectivity is checked directly: the graph is one cycle for every k = 3, …, 40 ([construct.py](scripts/construct.py)).

For k = 2 the circuit at n = 24 is Knuth's; an explicit one, found by the solver, is listed cell by cell in [tour_k2_n24.txt](scripts/tour_k2_n24.txt) and checked by [ham.py](scripts/ham.py).

## Lean

The whole theorem is checked in Lean 4 with Mathlib (toolchain v4.36.0): folder [lean/](lean/); run `lake exe cache get` and `lake build` there. The main statement is

```lean
theorem KL.main {k : ℕ} (hk : 2 ≤ k) :
    HasTour k (12*k) ∧ ∀ n, n < 12*k → ¬ HasTour k n
```

Here `HasTour k n` says that `leaperGraph k n` has a Hamiltonian cycle. That graph has vertex set `Fin n × Fin (2*k+1)` (column, row), and two cells are adjacent when their column and row distances are (1, 2k) or (2k, 1). `#print axioms KL.main` lists only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`.

- `Count`, `Comp`, `Cards`, `Lower`: the counting lemma and every n < 12k except 4k and 8k.
- `Four`: n = 4k.
- `Build*`, `Tour`, `NatTour`, `Two`: the circuit at n = 12k (the explicit list for k ≥ 3, checked by length and coverage; the solver's circuit for k = 2, checked by `decide`).
- `Eight1` to `Eight6`, `Comp8`: n = 8k. These files prove the degree-two counts in coordinates, the forced zigzags, the one-of-two choices at the zigzag ends, and the three options per component, with the fourth option ruled out as a closed cycle. They also define the eight piece shapes. A set of cells in which every cell has two circuit neighbours is shown to be everything or nothing (`closed_false`). So two pieces in adjacent classes whose ends are joined by two A-edges are impossible (`glue`, `no_cyc`).
- `AutoDefs`, `AutoData`, `AutoCheck`, `AutoSound`: the automaton.

The Lean automaton is a leaner version of the one in [auto8k.py](scripts/auto8k.py). It reads the classes in order. Its state is the 8 A-edge bits leaving the current class, the options of the current class and of class 0, and the 6 seam bits into class 0. It forbids only the short cycles just described, inside two adjacent classes or across the seam, and nothing else. Without that rule it reproduces the full count of degree-consistent configurations (69, 1,047 and 19,485 at q = 4, 6 and 8). With it, the reachable state sets after classes 0 to 6 have 96, 132, 368, 567, 567, 585 and 693 states, and the set after class 7 equals the set after class 3. So the sets have period 4 from class 3 on. The last class is q − 1, which is 3 or 1 mod 4, and no state in either set accepts. `AutoCheck` verifies the closure steps and the empty acceptance with `decide +kernel`. `AutoSound` turns this into a theorem about any even q ≥ 4. [automaton_8k.py](scripts/automaton_8k.py) is the same automaton in Python, and [gen_autodata.py](scripts/gen_autodata.py) writes [AutoData.lean](lean/KnuthLeaper/AutoData.lean) from its output.

## Computer checks (independent of the proof)

- [ham.py](scripts/ham.py) / [sweep.py](scripts/sweep.py) (OR-Tools CP-SAT with the circuit constraint): for k = 2, …, 8 every even n < 12k is infeasible and n = 12k is feasible. n = 12k is also feasible for k = 9, 10, 12.
- Theorem B spot checks: k = 3, n = 38 to 46 infeasible and 48 feasible; k = 4, n = 50, 56, 60, 66, 72, 78 infeasible and 64, 80 feasible.
- [force.py](scripts/force.py) (degree-two forcing only) already reaches a contradiction for every even n in [8k + 2, 12k − 2], k ≤ 10.

## Earlier claims

We found no earlier proof. Searched: GitHub issue, code and README searches (math/9411240, "Knuth" or "Beluhov" with "leaper", leaper and knight's tours), indexes of AI-written preprints and results, OpenAlex (works on leapers and the citers of Beluhov's paper) and DataCite (Zenodo).

Related work:
- G. Bullington, L. Eroh, S. Roth and S. Winters, *Tours of a generalized knight on rectangular chessboards*, São Paulo J. Math. Sci. 16 (2022) 893–914. Its abstract says it treats only the {1,4}-leaper (the case k = 2 here) and classifies "many (but not all)" board dimensions with closed tours; we have read the abstract but not the full text. The case k = 2 of our theorem (answer 24) was already settled by Knuth, so this paper cannot contain the case k ≥ 3.
- Recent AI-written work on Beluhov's projection-graph conjectures (for example wray-lee/oeis-conjectures-lean on GitHub, and several Zenodo records) concerns one-dimensional projection graphs, not this question. troytsv/project-lemma treats {r, r+1}-leapers on (3r+1)-row boards.
- Ong and Chia (Discrete Appl. Math. 2005) give only the necessary conditions n even and n ≥ 4k for this board.

## Files

- [construct.py](scripts/construct.py), [template.json](scripts/template.json): the construction and its check.
- [lower_bound_check.py](scripts/lower_bound_check.py): the counting lemma.
- [complemma.py](scripts/complemma.py), [auto8k.py](scripts/auto8k.py), [gen_auto.py](scripts/gen_auto.py): the n = 8k case (component lemma check and transfer automaton).
- [automaton_8k.py](scripts/automaton_8k.py), [gen_autodata.py](scripts/gen_autodata.py): the automaton used in Lean, and the generator of `lean/KnuthLeaper/AutoData.lean` (run both from this folder, the one that contains `lean/`).
- [lean/](lean/): the Lean proof of the whole theorem.
- [reduction_check.py](scripts/reduction_check.py): step 2 of the construction proof.
- [ham.py](scripts/ham.py), [sweep.py](scripts/sweep.py), [force.py](scripts/force.py): solver checks.
- [tour_k2_n24.txt](scripts/tour_k2_n24.txt): an explicit circuit for k = 2, n = 24 (cells (x,y) in tour order).
