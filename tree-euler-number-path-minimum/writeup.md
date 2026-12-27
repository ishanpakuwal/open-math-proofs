# Among trees, the path has the fewest alternating labelings (Ehrenborg–Farjoun, Conjecture 5.1)

**AI-assisted proof (Claude)**

**Status: proved.** For every tree T on n vertices, E(T) ≥ E_n, with equality only when T is the path P_n.

## The question

R. Ehrenborg and Y. Farjoun, *Asymptotics of the Euler number of bipartite graphs*, arXiv:0704.1782 (Adv. in Appl. Math. 44 (2010) 155–167), Section 5.

Let G be a bipartite graph with parts V_1, V_2. An *alternating labeling* is a bijection π: V → {1, …, n} such that π(u) < π(v) whenever u ∈ V_1 and v ∈ V_2 are adjacent. In other words, every vertex of V_1 is a local minimum and every vertex of V_2 is a local maximum. The *Euler number* E(G) is the number of alternating labelings. For the path, E(P_n) = E_n is the classical Euler number (1, 1, 1, 2, 5, 16, 61, …).

**Conjecture 5.1 (Ehrenborg–Farjoun).** For every tree T on n vertices, E(T) ≥ E_n, with equality only when T is the path P_n.

E(G) does not depend on which part is called V_1. Swapping the parts and replacing each label i by n + 1 − i is a bijection between the two kinds of labelings.

## Probabilistic form

Give the vertices independent uniform random values in [0, 1]. Then E(T) = n! · P_T, where P_T is the probability that the values are alternating, meaning each vertex of V_1 is below all its neighbours. So the conjecture says that P_T > P_{P_n} for every tree T other than the path.

**Pendant chains.** Put a value x at a vertex v of V_2 (a "maximum"). A *down–up chain of length a* hanging from v is a path v – w_1 – w_2 – ⋯ – w_a, where w_1 must be below v, w_2 above w_1, and so on. Let F_a(x) be the probability that a chain of length a hanging from a maximum with value x alternates. Then F_0 = 1, and conditioning on w_1 = y and reflecting values y ↦ 1 − y gives

F_a(x) = ∫_{1−x}^{1} F_{a−1}(z) dz.

So F_a is a polynomial with F_a(0) = 0 for a ≥ 1, and it is strictly increasing on [0, 1], because F_a'(x) = F_{a−1}(1 − x) > 0 for x < 1. (The generating function is Σ_a F_a(x) t^a = (cos(t(1 − x)) + sin(tx)) / cos t; it is not needed below.)

## Key lemma

**Lemma.** For all a, b ≥ 1 and every s ∈ [0, 1],

∫_s^1 F_a(x) F_b(x) dx ≥ ∫_s^1 F_{a+b}(x) dx,

and the inequality is strict for 0 < s < 1.

*Proof.* Let X be uniform on [0, 1], and let X > A_1 < A_2 > ⋯ be a down–up chain of independent uniforms A_1, …, A_a hanging from X. Write Alt for the event that this chain alternates. Let Y = A_a if a is even (then A_a is a local maximum), and Y = 1 − A_a if a is odd (then A_a is a local minimum).

*(i) Two formulas.* Given X = x, a second, independent chain of length b alternates with probability F_b(x). If instead the chain A is continued by b more vertices, the continuation hangs from A_a. If a is even, A_a is a maximum and the continuation alternates with probability F_b(A_a). If a is odd, A_a is a minimum, and by reflection the continuation alternates with probability F_b(1 − A_a). Therefore

∫_s^1 F_a F_b dx = E[1_{Alt} 1_{X>s} F_b(X)],  ∫_s^1 F_{a+b} dx = E[1_{Alt} 1_{X>s} F_b(Y)].

*(ii) Symmetry.* On Alt, the pair (X, Y) is exchangeable. Read the chain X, A_1, …, A_a backwards, starting at A_a.
- If a is even, A_a is a maximum, and the reversed sequence is a down–up chain of length a hanging from A_a that ends at X.
- If a is odd, reverse the sequence and also reflect every value v ↦ 1 − v. This gives a down–up chain hanging from 1 − A_a = Y whose last vertex has value 1 − X, so its own "Y" equals X.

In both cases the map preserves the uniform measure on [0, 1]^{a+1} and maps Alt onto itself, while swapping X and Y. So under the measure 1_{Alt} dP, the pairs (X, Y) and (Y, X) have the same law.

*(iii) Conclusion.* Write g = F_b, which is increasing, and E' for expectation against 1_{Alt} dP. Using exchangeability twice:

E'[1_{X>s} g(X)] − E'[1_{X>s} g(Y)]
 = E'[1_{X>s} g(X)] − E'[1_{Y>s} g(X)]
 = E'[g(X) 1_{X>s≥Y}] − E'[g(X) 1_{Y>s≥X}]
 = E'[g(X) 1_{X>s≥Y}] − E'[g(Y) 1_{X>s≥Y}]
 = E'[(g(X) − g(Y)) 1_{X>s≥Y}] ≥ 0,

because X > Y on that event. For 0 < s < 1, the event {X > s ≥ Y} ∩ Alt has positive probability and g is strictly increasing, so the inequality is strict. ∎

## The transformation

Let v be a vertex of T of degree at least 3, and suppose two of its branches are pendant paths: v – p_1 – ⋯ – p_a and v – q_1 – ⋯ – q_b, with a, b ≥ 1, where p_a and q_b are leaves and every other p_i, q_j has degree 2. Let T' be the tree obtained by deleting q_1, …, q_b and attaching a path of b new vertices at p_a. So T' has a pendant path of length a + b at v, and the same number of vertices as T. We may assume v ∈ V_2, since otherwise we reflect all values.

Condition on the value x of v. The two pendant paths alternate with probabilities F_a(x) and F_b(x) in T, and the long path alternates with probability F_{a+b}(x) in T'. Every other branch of v is rooted at a neighbour u, which must have a value y < x. Given x, that branch alternates with probability ∫_0^x h_u(y) dy, where h_u(y) is the conditional probability for the rest of the branch. Each of these factors is nonnegative, increasing in x, and 0 at x = 0. Let R(x) be their product, which is the same function for T and T'. Then R is a nonnegative, increasing polynomial with R(0) = 0, and R is not identically 0, because v has degree at least 3. So

P_T − P_{T'} = ∫_0^1 R(x) D(x) dx, where D = F_a F_b − F_{a+b}.

Integrate by parts, using R(0) = 0:

∫_0^1 R D dx = ∫_0^1 R'(s) ( ∫_s^1 D(x) dx ) ds.

By the Lemma the inner integral is positive on (0, 1). Since R' ≥ 0 and R' is not identically 0, this gives P_T > P_{T'}.

## Proof of the conjecture

Let T be a tree that is not a path. Root T at a vertex of degree at least 3, and let v be a vertex of degree at least 3 that is as far from the root as possible. Every branch of v away from the root contains no vertex of degree at least 3, so it is a pendant path. There are at least two such branches (if v is the root, at least three). The transformation above gives a tree T' on the same n vertices with one leaf fewer and E(T') < E(T). Repeat this until a path is reached. Then E(T) > E(P_n) = E_n for every tree T other than the path. ∎

## Checks (computation)

- all_trees_check.py counts alternating labelings exactly, by dynamic programming over vertex subsets, for every non-isomorphic tree on n ≤ 15 vertices (7,741 trees at n = 15). The path is the unique minimum in every case. The runner-up always has exactly one vertex of degree 3. Output to n = 14 is in all_trees_check_output.txt.
- tail_integral_check.py computes the polynomials F_a exactly and checks that ∫_s^1 (F_a F_b − F_{a+b}) has no root in (0, 1) and is nonnegative there, for 1 ≤ a ≤ b ≤ 12 and a + b ≤ 25.
- domination_check.py checks a discrete form of the Lemma, which is stronger: when the labels 1, …, a + b + 1 are counted by the label of X, the two-chain labelings dominate the single-chain labelings in every upper tail. Checked for a, b ≤ 8, a + b ≤ 15.

## Earlier claims

Searched: GitHub code search (author names, "Euler number" with tree and "alternating labeling"), Zenodo, the 10m-u open-problems catalog, the kolinhuang0427 results README, Stanley's survey of alternating permutations (arXiv:0912.4240, which does not mention it), and web searches. No proof or claim was found. The published version (Adv. in Appl. Math. 2010) could not be opened from here, so whether it still states the conjecture was not confirmed.

## Lean check

TreeEulerPath.lean (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound). Nothing is assumed: the main theorem `TreeEuler.tree_euler_ge_path` is complete.

**Checked in Lean.** For every tree T on a finite vertex set of size n and every proper 2-colouring of it, E(T) ≥ E(P_n), with equality exactly when T is isomorphic to the path on n vertices. E(T) is defined directly as the number of bijections from the vertices to {0, …, n − 1} in which every vertex of one colour class gets a smaller label than all its neighbours. Lean also checks that every tree has a proper 2-colouring, that the two colourings of a tree give the same count, and that the count is unchanged under graph isomorphism.

**How the Lean proof differs from the write-up.** It is the same argument in a discrete form, so no integrals or polynomials are needed. The probability that random values in [0, 1] alternate is replaced by the number of alternating maps into {0, …, N − 1}, for a large N. Maps that are not one-to-one number at most n²·N^(n−1), so they cannot change the comparison. The exchangeability step of the Lemma (reversing the chain, and reflecting it when a is odd) is carried out on these counts. The tail inequality then gives a gap of at least M^n when N = 12M. The pendant paths are found differently from the write-up. A degree count shows that a tree has more leaves than vertices of degree at least 3. From each leaf, Lean takes a shortest path to the nearest such vertex, and two leaves must share the same nearest vertex. Lean then proves that the merged graph is again a tree and that a tree with all degrees at most 2 is the path. The induction runs on the value of E itself.

**By hand or by script.** Nothing in the theorem. The generating function of F_a and the computer checks in "Checks (computation)" are not part of the Lean proof.
