# The inertia bound is tight for the Paley graph on 13 vertices

**AI-assisted proof (Claude)**

> **Answered earlier.** This question was already settled by Sinkovic in the journal version of the paper (J. Algebraic Combin. 47 (2018) 39–50). N. A. Nielsen's master's thesis *The tightness of the inertia bound of graphs* (Aalborg University, 1 June 2018), Example 4.4, reproduces a tight weight matrix for P(13) and credits it to Sinkovic (2018, p. 40). We know the journal text only through that thesis; the arXiv version quoted below still asks the question. What this folder adds is a Lean verification with a different explicit matrix.

## Question

J. Sinkovic, "A graph for which the inertia bound is not tight", J. Algebraic Combin. 47 (2018) 39–50, arXiv 1609.02826. Sinkovic shows that the Paley graph P(17) has no optimal weight matrix. In the Conclusion the arXiv version asks:

> Does there exist an optimal weight matrix for Paley 13?

The paper calls it "somewhat unsatisfying that Paley 13 remains undetermined", and notes that no non-negative weight matrix of P(13) is optimal. Tightness was known for every vertex-transitive graph on at most 12 vertices (Elzinga; Elzinga–Gregory).

Definitions, as in the paper:
- A *weight matrix* of a graph G on n vertices is a real symmetric n×n matrix W with zero diagonal and W_ij = 0 whenever ij is not an edge.
- The inertia (Cvetković) bound says α(G) ≤ min(n − n₊(W), n − n₋(W)), where n₊ and n₋ count the positive and negative eigenvalues.
- W is *optimal* if equality holds.

## A tight weight matrix (Lean-checked)

P(13) has vertex set Z/13, with i ~ j when i − j is a nonzero square mod 13, that is, in {1, 3, 4, 9, 10, 12}. It has 39 edges and α(P(13)) = 3.

The integer matrix below is a weight matrix of P(13). Its nonzero entries sit exactly on the 39 edges, with weights in {±1, ±2, ±3, ±4}.

```
 0  3  0  4  3  0  0  0  0 -2  2  0 -2
 3  0  4  0 -3 -2  0  0  0  0  2  2  0
 0  4  0  2  0  3 -4  0  0  0  0 -2  2
 4  0  2  0 -3  0 -3 -2  0  0  0  0  2
 3 -3  0 -3  0 -2  0 -2 -2  0  0  0  0
 0 -2  3  0 -2  0  1  0  2 -2  0  0  0
 0  0 -4 -3  0  1  0 -1  0  3 -4  0  0
 0  0  0 -2 -2  0 -1  0  2  0 -3 -2  0
 0  0  0  0 -2  2  0  2  0  3  0  3  3
-2  0  0  0  0 -2  3  0  3  0 -2  0 -4
 2  2  0  0  0  0 -4 -3  0 -2  0 -4  0
 0  2 -2  0  0  0  0 -2  3  0 -4  0 -3
-2  0  2  2  0  0  0  0  3 -4  0 -3  0
```

**Claim.** W has inertia (n₊, n₀, n₋) = (10, 0, 3). So min(13 − 10, 13 − 3) = 3 = α(P(13)), and W is optimal.

**Proof (exact).** The characteristic polynomial of W, computed in exact integer arithmetic, is

x¹³ − 282x¹¹ + 436x¹⁰ + 24911x⁹ − 90772x⁸ − 601412x⁷ + 4228316x⁶ − 10133801x⁵ + 12457940x⁴ − 8641378x³ + 3403136x² − 707047x + 59904.

W is real symmetric, so every root is real. For a polynomial with only real roots, Descartes' rule of signs is exact. The coefficients have 10 sign changes, so there are 10 positive roots. The polynomial at −x has 3 sign changes, so there are 3 negative roots. The constant term 59904 is nonzero, so 0 is not an eigenvalue. Numerically the eigenvalues are −11.44, −10.47, −9.47, 0.297, 0.429, 0.491, 0.619, 0.986, 1.055, 2.571, 5.925, 7.447 and 11.562.

α(P(13)) = 3 is classical. It is also rechecked in code/ver.py.

## What this changes

Sinkovic cites computer checks: every graph on at most 10 vertices, and every vertex-transitive graph on at most 12 vertices, attains the inertia bound (Elzinga; Elzinga–Gregory). In the arXiv version P(13) was the smallest vertex-transitive graph still undecided; the journal version already settles it (see the note at the top), and the matrix here is a second, Lean-checked example. P(17) remains Sinkovic's example of a vertex-transitive graph that does not. We say nothing about the vertex-transitive graphs on 14 to 16 vertices; we have not checked them.

## Lean

`lean/Paley13Inertia.lean` has 531 lines and 156 theorems. It uses only the standard axioms (propext, Classical.choice, Quot.sound): no sorry and no native_decide. Finite checks use `decide +kernel`, which the kernel checks.

Main theorem `Paley13.paley13_inertia_tight`: there is a real matrix A indexed by ZMod 13, Hermitian (here, symmetric), such that:
- A is zero off the edges of the Paley graph G, where i ~ j iff i ≠ j and i − j is a square; in particular A is zero on the diagonal;
- A is nonzero exactly on the edges, and its entries are integers;
- npos A = 10 and nneg A = 3, where these count the positive and negative values of Mathlib's `Matrix.IsHermitian.eigenvalues`;
- G.indepNum = 3 = min(13 − npos, 13 − nneg).

How the eigenvalue count is proved:
- Mathlib's `IsHermitian.charpoly_eq` gives det(tI − A) = ∏ (t − λᵢ).
- If det(aI − A)·det(bI − A) < 0 with a ≤ b, some eigenvalue lies strictly between a and b, because every factor with λᵢ outside (a, b) has the same sign at a and at b.
- 13 disjoint intervals with rational ends (in hundredths: −12/−11, −11/−10, −10/−1, then 0.1/0.35 up to 10/12) each show a sign change. So there are 13 distinct eigenvalues in them: the 3 in intervals below 0 are negative and the 10 in intervals above 0.1 are positive. Since npos + nneg ≤ 13, both counts are exact.
- Each determinant det(aI − 100W), with a an integer, is certified exactly. There is an integer lower-triangular T and an upper-triangular V with T·N = V, checked by the kernel, and det = ∏ diag V / ∏ diag T.
- α = 3: an independent triple {0, 2, 7}. No 4 pairwise non-adjacent vertices: checked for triples with 0 as the first vertex, then moved by translation i ↦ i − a, which preserves adjacency.

## How it was found

Projected gradient ascent on the 4th-smallest eigenvalue, over the 39 edge weights normalised to norm 1, from random starts with log-normal magnitudes (code/search.py). The best real matrix has λ₄ ≈ 0.0368. Scaling it by 16 and rounding gives the integer matrix above, with λ₄ ≈ 0.297.

Local optimisation of a low eigenvalue is unreliable, so only the exact check above counts.

## Earlier claims

- Searched OpenAlex by title ("inertia bound", "Paley inertia"), including the 10 OpenAlex citers of the paper.
- Grepped the arXiv TeX of Kwan–Wigderson 2312.04925, 2505.07305, 2606.01761, 2611.24865 and 2611.27000 for "Paley": they mention only P(17).
- Searched He's preprint index, GitHub code, issues and READMEs (the arXiv id, "Paley" with "inertia bound", Sinkovic), isitsolved/journal, blakestone-x/math and MathNotSlop. DataCite (retried): no records for "inertia bound" with Paley, or Sinkovic with inertia, since 2025.
- RyGuy108/conjecture-lab (24 Dec 2026) claims 11-vertex graphs whose bound is not tight, and notes that its literature search on "Paley 13" found nothing. It doesn't settle P(13).
- The question is older than the paper: R. J. Elzinga's PhD thesis (Queen's University, 2007) is reported to name P(13) as the smallest vertex-transitive graph left open; we have not read the thesis.
- A 2017 conference abstract by Sinkovic announces an undergraduate project with Z. Dockstader on graphs where the bound is not tight; it names no graph, and we found no paper from it.
- Later papers on the inertia bound that we read (Kwan–Wigderson 2312.04925; 2312.09524; Chen–Zhang 2611.27000) do not treat P(13).
- **Missed at first:** the journal version (Sinkovic 2018, p. 40) already gives a tight weight matrix for P(13), as reproduced in Nielsen's Aalborg thesis, Example 4.4 (note at the top).

## Files

- code/ver.py: exact check (sympy characteristic polynomial, Descartes count, α by networkx).
- code/matrix.txt: the matrix and its numerical eigenvalues.
- code/search.py: the search.
- code/gen.py, code/genlean.py: generate the determinant certificates in the Lean file.
- lean/Paley13Inertia.lean: the full Lean proof.
