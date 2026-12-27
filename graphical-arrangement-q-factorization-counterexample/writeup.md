# q-factorization of graphical arrangements does not force a nice elimination order (Oh–Postnikov–Yoo, Conjecture 24)

**AI-assisted proof (Claude)**

**Status: disproved.** We give explicit 6-vertex counterexamples, including a chordal one. Exhaustive search shows that the conjecture holds for every labelled graph with at most 5 vertices and fails for 91 of the 32,768 labelled graphs on 6 vertices. It also fails for inversion graphs of permutations, the paper's own setting, first at n = 8 (12 of 40,320 permutations, e.g. w = 54876132).

## The question

S. Oh, A. Postnikov and H. Yoo, *Bruhat order, smooth Schubert varieties, and hyperplane arrangements*, arXiv:0709.3259 (J. Combin. Theory Ser. A 115 (2008)), Section 8.

For a graph G on the vertex set {1, …, n}, let

R_G(q) = Σ_O q^{des(O)},

where O runs over the acyclic orientations of G, and des(O) is the number of edges oriented i → j with i > j. Equivalently, R_G counts the regions of the graphical arrangement by their distance from the base region.

A perfect elimination ordering v_1, …, v_n of a chordal graph is *nice* if, for each i, the neighbours of v_i among v_1, …, v_{i−1} are either all larger than v_i or all smaller than v_i. The paper's Corollary 16 shows that a nice perfect elimination ordering makes R_G(q) a product of q-numbers [a]_q = 1 + q + ⋯ + q^{a−1}, namely ∏ [e_i + 1]_q, where e_1, …, e_n are the exponents.

**Conjecture 24 (Oh–Postnikov–Yoo).** For a graph G, the polynomial R_G(q) factors as a product of q-numbers if and only if G has a nice perfect elimination ordering.

The "if" direction is the paper's Corollary 16. We show that the "only if" direction is false.

## Counterexample 1 (not chordal)

Take G on {1, …, 6} with the 8 edges

13, 15, 16, 23, 24, 26, 34, 45.

Then

R_G(q) = 1 + 6q + 17q² + 30q³ + 36q⁴ + 30q⁵ + 17q⁶ + 6q⁷ + q⁸ = [3]_q² [2]_q⁴.

The product can be checked by hand: [3]_q² = 1 + 2q + 3q² + 2q³ + q⁴ and [2]_q⁴ = 1 + 4q + 6q² + 4q³ + q⁴. Their product has coefficients 1, 6, 17, 30, 36 and is symmetric. The 144 = 3²·2⁴ acyclic orientations, counted by descents, give exactly these coefficients (see the check below).

G is not chordal: 1–3–4–5–1 is an induced 4-cycle, since neither 14 nor 35 is an edge. So G has no perfect elimination ordering at all, and in particular no nice one. Yet R_G(q) is a product of q-numbers.

## Counterexample 2 (chordal)

One might hope the conjecture holds for chordal graphs. It does not. Take G on {1, …, 6} with the 10 edges

12, 13, 14, 16, 23, 34, 36, 45, 46, 56.

G is chordal, and

R_G(q) = 1 + 5q + 14q² + 27q³ + 39q⁴ + 44q⁵ + 39q⁶ + 27q⁷ + 14q⁸ + 5q⁹ + q¹⁰ = [4]_q [3]_q³ [2]_q.

This is exactly the product ∏ [e_i + 1]_q over the exponents {0, 1, 2, 2, 2, 3}, which is the formula of Corollary 16. But an exhaustive check of all 720 vertex orderings shows that no perfect elimination ordering of G is nice. So the formula of Corollary 16 can hold even when its hypothesis fails.

## Search

search_all_labelled_graphs.py computes R_G(q) for every labelled graph on n ≤ 6 vertices, using an inclusion–exclusion recursion over source sets that it cross-checks against direct enumeration. For each graph it tests whether R_G(q) is a product of q-numbers, and whether G has a nice perfect elimination ordering. Results (search_output.txt):

- n ≤ 5: the two properties agree for all 1,024 labelled graphs on 5 vertices (and all smaller ones). So the conjecture holds there.
- n = 6: they disagree for 91 of the 32,768 labelled graphs. Of these, 15 are chordal. In every disagreement R_G factors but there is no nice ordering; the other direction never fails, as Corollary 16 guarantees.

verify_examples.py is a separate, deliberately naive check of the two counterexamples. It enumerates all orientations, tests acyclicity by trying every vertex order, and tests every vertex ordering for a nice perfect elimination ordering. Output is in verify_examples_output.txt.

## Inversion graphs of permutations

The paper's main setting is the inversion graph G_w of a permutation w (edges ij with i < j and w(i) > w(j)). The conjecture also fails there, but only from n = 8 on.

- n ≤ 7: for all 720 + 5,040 permutations, R_{G_w}(q) is a product of q-numbers exactly when G_w has a nice perfect elimination ordering.
- n = 8: the two properties disagree for 12 of the 40,320 permutations. In each, R_{G_w} factors but G_w has no nice ordering.

One example is w = 54876132. Here

R_{G_w}(q) = 1, 8, 33, 95, 215, 406, 662, 952, 1224, 1419, 1490, 1419, … (symmetric, degree 20) = [6]_q [5]_q [4]_q² [3]_q [2]_q³.

G_w is not chordal: the letters 5, 8, 1, 3 in positions 1, 3, 6, 7 form a 3412 pattern, which gives the induced 4-cycle 1–6–3–7–1 (1 and 3 are not joined since 5 < 8, and 6 and 7 are not joined since 1 < 3). So it has no perfect elimination ordering at all. All 12 permutations contain 3412 and avoid 4231, 35142, 42513 and 351624. Their inversion graphs are all non-chordal, with 20 or 21 edges; the factorizations are [6][5][4]²[3][2]³ or [6][5]²[4][3][2]³. The list is in inversion_graphs_output.txt.

Since these w contain 3412, they are not smooth, so by the paper's Theorem 7, R_w(q) ≠ P_w(q) for them, even though R_w(q) factors. For chordal inversion graphs with n ≤ 8, the conjecture holds (all 12 disagreements are non-chordal); that is the one restricted form we did not refute.

Method: inversion_graphs_rg.c computes R_{G_w} for all w by the same inclusion–exclusion over source sets. inversion_graphs_crosscheck.py compares it with direct enumeration for all 720 permutations of size 6 (no mismatches), and inversion_graph_example_bruteforce.c enumerates all 2²⁰ orientations for w = 54876132 and gets the same coefficients. inversion_graphs_check.py and inversion_graphs_detail.py test factorization, nice orderings, chordality and patterns.

## Earlier claims

Searched: GitHub code search, Zenodo, the 10m-u catalog, the kolinhuang0427 README, and papers citing Oh–Postnikov–Yoo (arXiv:1405.1608, arXiv:2212.03915, arXiv:2609.02249). None mentions Conjecture 24. Their Conjecture 23 (the Weyl group version of Theorem 7) is a different statement; we did not check its status. The journal version was not read.

## Lean check

GraphicalArrangement.lean (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound). Kernel `decide` only, no native_decide. The two final theorems `OPY.conj24_false_E1` and `OPY.conj24_false_E2` each refute the "only if" half of Conjecture 24 on six vertices.

Checked in Lean, nothing assumed:
- Definitions taken literally from the paper: an orientation directs each edge; it is acyclic if there is no directed closed walk of positive length; des(O) counts edges oriented i → j with i > j; R_G(q) = Σ_O q^des(O) over acyclic orientations, as a polynomial over ℕ; [a]_q = 1 + q + ⋯ + q^(a−1). A perfect elimination ordering requires the earlier neighbours of each vertex to form a clique; nice is Definition 15 word for word.
- A general lemma that "no directed closed walk" is equivalent to "every nonempty vertex set has a vertex with no arc into the set" (proved, pigeonhole for one direction), so the counts can be computed by the kernel.
- Counterexample 1: R_G = [3]_q² [2]_q⁴ (coefficients 1, 6, 17, 30, 36, 30, 17, 6, 1), and G has no perfect elimination ordering at all (all 720 orderings).
- Counterexample 2 (chordal): R_G = [4]_q [3]_q³ [2]_q (coefficients 1, 5, 14, 27, 39, 44, 39, 27, 14, 5, 1), and none of the 720 orderings is a nice perfect elimination ordering.

Not in Lean: the search over all graphs on at most 6 vertices and the inversion-graph results (computer checks, see above).
