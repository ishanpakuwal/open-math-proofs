# Increasing versus 213…k patterns in permutations avoiding T_m (Reifegerste, Conjecture 5.2)

**AI-assisted proof (Claude)**

**Status: proved** for all m ≥ 3, k ≥ 1 and n. The proof uses the Ferrers-board method of Babson–West and Backelin–West–Xin, plus one new lemma (Lemma 3). Exact counts agree for 3 ≤ m, k ≤ 6 and n ≤ 11. The bijection and the lemma were also checked directly on all permutations of length at most 8 for several (m, k).

## The question

A. Reifegerste, *On the diagram of Schröder permutations*, Electron. J. Combin. 9(2) (2003), #R8, arXiv:math/0209227, Section 5.

For m ≥ 3, let T_m be the set of permutations τ ∈ S_m with τ_{m−1} = m and τ_m = m − 1, that is, all patterns σ_1 ⋯ σ_{m−2} m (m−1). For example, T_3 = {132} and T_4 = {1243, 2143}.

**Conjecture 5.2 (Reifegerste).** For m ≥ 3 and all n and k,

|S_n(T_m ∪ {12⋯k})| = |S_n(T_m ∪ {213⋯k})|.

The case m = 3 (132-avoiding permutations) was already known. The paper's Theorem 3.3 gives m = 4, and the paper notes that the same argument handles k = 3 for every m. For k ≤ 2 the statement is trivial: both sides are 0 when k = 1, and both are 1 when k = 2 (the decreasing and the identity permutation, each of which avoids T_m).

## Conventions

A permutation π ∈ S_n is drawn as the points (i, π_i): x is the position and y is the value. "Q is NE of P" means x_Q > x_P and y_Q > y_P. A *cell* is any lattice point (x, y) with 1 ≤ x, y ≤ n. For a cell c, let N(c) be the number of points of π strictly SW of c.

An *inversion* is a pair of points P, Q with x_P < x_Q and y_P > y_Q. Its *corner* is the cell (x_P, y_Q), which lies directly below P and directly left of Q.

**Lemma 0 (T_m as a corner condition).** π contains a pattern of T_m if and only if some inversion has a corner c with N(c) ≥ m − 2.

*Proof.* An occurrence of σ m (m−1) consists of m − 2 points followed by an inversion (P, Q), all m − 2 points lying left of P and below Q, that is, SW of the corner. ∎

Fix k ≥ 3 and write ι = 12⋯(k−2). Let C = C(π) be the set of cells that have an increasing sequence of k − 2 points of π strictly NE of them. C is *down-left closed*: a cell SW of (or directly below or left of) a cell of C is in C. Call a point a *C-point* if its own cell is in C.

## The board bijection

**Lemma 1.** (a) A cell c is in C if and only if some increasing sequence of k − 2 points that are not C-points lies NE of c.
(b) π contains 12⋯k if and only if two C-points form a 12 pattern.
(c) π contains 213⋯k if and only if two C-points P, Q form an inversion whose cell (x_Q, y_P) lies in C.

*Proof.* (a) Take a longest increasing sequence w_1, …, w_L NE of c, where L ≥ k − 2. For j > L − (k − 2), the longest increasing sequence NE of w_j has exactly L − j ≤ k − 3 points: it has at least that many, and more would lengthen the sequence from c. So the last k − 2 points w_j are not C-points.

(b) An occurrence P < Q < z_1 < ⋯ < z_{k−2} makes P and Q C-points. Conversely, if Q is a C-point NE of a point P, then P, Q and the k − 2 points NE of Q form 12⋯k.

(c) In an occurrence P, Q, z_1, …, z_{k−2} of 21 ⊕ ι, the z's are NE of the cell (x_Q, y_P). So that cell is in C, and so are P and Q, which lie left of and below it. The converse is the same argument read backwards. ∎

Let X be the set of columns and Y the set of rows of the C-points. The *board* B consists of the cells of X × Y that lie in C. Since C is down-left closed, B is a Ferrers board. The C-points form a full rook placement on B.

Now let Φ(π) be the permutation obtained by keeping all non-C-points and replacing the C-points by the unique full placement on B with no inversion (P, Q) whose cell (x_Q, y_P) lies in C. Such a placement exists and is unique: going through the columns of X from the shortest to the tallest, put each rook in the highest free row that its column reaches. (If P were left of and above Q with (x_Q, y_P) in the board, then row y_P was free and within reach when Q's column was filled, and Q would have taken it.) Conversely, Φ⁻¹ replaces the C-points by the unique *decreasing* placement on B. That placement exists whenever any full placement does, because a full placement exists exactly when the i-th shortest column reaches at least i rows of Y, and then giving the i-th column from the right the i-th row from the bottom works.

**Lemma 2.** C(Φ(π)) = C(π), and the non-C-points of π and Φ(π) are the same. Hence Φ is a bijection from S_n(12⋯k) to S_n(213⋯k).

*Proof.* If c ∈ C(π), Lemma 1(a) gives a sequence of non-C-points NE of c, and these points are still in Φ(π). Conversely, take an increasing sequence of k − 2 points of Φ(π) NE of c. If all of them are non-C-points of π, then c ∈ C(π). Otherwise one of them lies in a cell of C(π) that is NE of c, and c ∈ C(π) by down-left closure. The bijection statement then follows from Lemma 1(b) and (c): avoiding 12⋯k means the C-points are decreasing, and avoiding 213⋯k means they form the other extremal placement. ∎

(This is the classical Babson–West / Backelin–West–Xin argument for 12 ⊕ τ versus 21 ⊕ τ with τ increasing.)

## The new ingredient: T_m is decided outside the board

**Lemma 3.** Let π avoid 12⋯k or avoid 213⋯k. If some inversion has its corner c in C and N(c) ≥ 1, then some inversion has its corner c* outside C and N(c*) ≥ N(c).

*Proof.* N is monotone: if c′ is weakly NE of c, then N(c′) ≥ N(c). Among all inversions whose corner is weakly NE of c, the given one being such, choose (P′, Q′) with corner c′ = (x_{P′}, y_{Q′}) maximising x + y. Then N(c′) ≥ N(c) ≥ 1. Suppose, for a contradiction, that c′ ∈ C. Let z_1 < ⋯ < z_{k−2} be an increasing sequence strictly NE of c′. There are three cases.

- If y_{z_1} < y_{P′}, then (P′, z_1) is an inversion. Its corner (x_{P′}, y_{z_1}) lies directly above c′, contradicting maximality.
- If x_{z_1} < x_{Q′}, then (z_1, Q′) is an inversion. Its corner (x_{z_1}, y_{Q′}) lies directly right of c′, again a contradiction.
- Otherwise z_1 is NE of both P′ and Q′.
  - If π avoids 213⋯k, this is already a contradiction: P′, Q′, z_1, …, z_{k−2} form 213⋯k.
  - If π avoids 12⋯k: since N(c′) ≥ 1, there is a point W SW of c′. Then W is SW of Q′, and W, Q′, z_1, …, z_{k−2} form 12⋯k, a contradiction.

So c′ ∉ C, and c* = c′ works. ∎

The hypothesis N(c) ≥ 1 is needed: in π = 213 with k = 3 (which avoids 123), the only inversion has its corner in C and N = 0.

## Proof of the conjecture

Let k ≥ 3 and m ≥ 3, and let π ∈ S_n(12⋯k). By Lemma 0 and Lemma 3 (using m − 2 ≥ 1), π contains T_m if and only if

(★) some inversion of π has its corner c outside C and N(c) ≥ m − 2.

The same holds for Φ(π) ∈ S_n(213⋯k). Condition (★) is the same for π and Φ(π), for three reasons.

- **Same inversions.** If the corner of an inversion (P, Q) is outside C, then neither P nor Q is a C-point: a C-point above or to the right of the corner would put the corner in C, by down-left closure. So these inversions use only non-C-points, which Φ does not move, and C does not change (Lemma 2).
- **Same counts, non-C-points.** For a cell c ∉ C, the non-C-points SW of c are the same for both permutations.
- **Same counts, C-points.** Every cell of C in a column x ≥ x_c lies below y_c, since otherwise c ∈ C. So every C-point in a row y ≥ y_c lies in a column x < x_c. Hence the number of C-points SW of c equals (number of C-columns left of x_c) − (number of C-rows at or above y_c), which does not depend on how the C-points are placed.

Therefore π avoids T_m if and only if Φ(π) does, and Φ restricts to a bijection

S_n(T_m ∪ {12⋯k}) → S_n(T_m ∪ {213⋯k}). ∎

The bijection Φ does not depend on m, so one map works for all m at once.

## Checks

- check_counts.c counts both sides directly from the definitions, for 3 ≤ m, k ≤ 6 and n ≤ 11. All 176 pairs agree (check_counts_output.txt). For example, m = 6, k = 6, n = 11 gives 10,336,149 on both sides.
- check_bijection.py builds Φ by brute force over all placements on the board, asserting that the placement is unique. For (m, k) = (3,3), (4,3), (4,4), (5,4), (5,5), (6,4) and all n ≤ 8, it checks three things (check_bijection_output.txt):
  - Φ is a bijection S_n(12⋯k) → S_n(213⋯k);
  - π avoids T_m exactly when Φ(π) does;
  - Lemma 3 holds on every permutation that avoids 12⋯k or 213⋯k.

## Earlier claims

Searched: GitHub code search, Zenodo, the 10m-u open-problems catalog, the kolinhuang0427 README, and web searches for the conjecture and for papers citing Reifegerste's article. We found no proof or other claim. Related work by the same author (arXiv:math/0301033, a generalized Simion–Schmidt bijection) concerns a different equivalence. We did not do a full forward-citation search of the EJC article.

## Lean check

SchroderWilf.lean (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound). The main theorem `Reif.conjecture_5_2'` states the conjecture for every n and all m ≥ 3, k ≥ 3, with pattern containment defined in the usual way (some positions f(0) < ⋯ < f(m−1) whose values are in the same relative order as the pattern) and T_m defined as the set of τ ∈ S_m with τ_{m−1} = m and τ_m = m − 1.

Checked in Lean, nothing assumed: Lemma 0, Lemma 1 (a)–(c), Lemma 2, Lemma 3, the invariance of condition (★) (same inversions, same counts of non-C-points and of C-points), and the final count.

One step is proved by a different route than in the text. Instead of building the two extremal placements on the board by the greedy rule, Lean groups the permutations by the set C together with the non-C-points. In each group, a permutation minimising Σ i·π(i) avoids 12⋯k and one maximising it avoids 213⋯k (swapping the values of two C-points keeps the permutation in its group and changes the sum). Each of these is unique in its group, by comparing two candidates at the rightmost position where they differ. This gives exactly the bijection Φ of the text, so the argument is the same. No error was found in the write-up.

Not in Lean: the trivial cases k ≤ 2, and the computer checks listed above.
