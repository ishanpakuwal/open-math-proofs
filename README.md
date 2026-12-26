# Open math proofs

Write-ups, Lean files and check scripts for twenty-two results on open questions and conjectures in graph theory, combinatorics and computational mathematics.

**AI-assisted proofs (Claude).** Treat each result as a claim to be checked. "Lean-checked" below means that Lean accepted the stated formal theorem. It does not replace a person confirming that the formal statement matches the original question.

The prior-art searches were done on 25 and 26 December 2026. They can miss things, so "none found" does not mean "first". If you know of an earlier proof or find an error, please open an issue.

## Overview

| # | Result | Answer | Lean coverage | Earlier claims |
|---|---|---|---|---|
| 1 | [Wild-matching Ramsey numbers of cycles](#1-wild-matching-ramsey-numbers-of-cycles) | Two families of values determined | None | None found |
| 2 | [Subcubic spanning trees](#2-subcubic-spanning-trees-under-an-ore-type-condition) | Yes | Some steps only | None found |
| 3 | [Algebraic connectivity bound](#3-algebraic-connectivity-and-far-apart-vertices) | Conjecture proved | Full conjecture | **Unsettled** |
| 4 | [Cops and Attacking Robbers ratios](#4-cops-and-attacking-robbers-ratios) | Yes, in a stronger form | None | **Original question already claimed by others** |
| 5 | [Distance eigenvalue −1 of trees](#5-the-distance-eigenvalue-1-of-a-family-of-trees) | Yes | Full result | None found |
| 6 | [Nath–Paul conjecture](#6-the-nathpaul-conjecture) | Conjecture proved | None | None found |
| 7 | [Bapat's monotonicity conjectures](#7-bapats-monotonicity-conjectures) | Both disproved | Full counterexamples | None found |
| 8 | [Adding an arc to a digraph](#8-adding-an-arc-to-a-digraph) | No (a small counterexample) | Counterexample checked | None found |
| 9 | [Trees with few distinct level eigenvalues](#9-trees-with-few-distinct-level-eigenvalues) | Partial: 3 and 4 eigenvalues settled | Spectra of two special trees only | **One part already known** |
| 10 | [Two binary tree patterns](#10-two-binary-tree-patterns) | Yes, the counts are equal | Full result | **Unsettled** |
| 11 | [Permutations with few inversions](#11-permutations-with-few-inversions) | Conjecture proved | None | None found |
| 12 | [Bijections of p-element subsets](#12-bijections-of-p-element-subsets) | Partial: a middle range stays open | None | None found |
| 13 | [Sandpile group of a cycle of cliques](#13-sandpile-group-of-a-cycle-of-cliques) | Conjecture proved | None | **Unsettled** |
| 14 | [Distance-critical graphs](#14-distance-critical-graphs) | Partial: a smaller example, exact minimum open | None | None found |
| 15 | [Scheduling with k rejections](#15-scheduling-with-k-rejections) | One half of a conjecture proved | None | None found |
| 16 | [Worst-case divergence from exponential families](#16-worst-case-divergence-from-exponential-families) | Numerical part of a conjecture proved | None | **Unsettled** |
| 17 | [A beta-function inequality](#17-a-beta-function-inequality) | Conjecture proved | None | None found |
| 18 | [Representation number of king graphs](#18-representation-number-of-king-graphs) | Partial: boards whose shorter side is 3 to 16 | None | None found |
| 19 | [Representation number of toroidal grids](#19-representation-number-of-toroidal-grids) | Conjecture disproved | Six explicit counterexamples | None found |
| 20 | [Counting king permutations](#20-counting-king-permutations) | Two counting questions answered | None | **Unsettled** |
| 21 | [Billiard orbits in fat hooks](#21-billiard-orbits-in-fat-hooks) | Partial: a fast method, closed formulas in four cases | None | None found |
| 22 | [Representation number of bishop graphs](#22-representation-number-of-bishop-graphs) | Partial: boards with four rows | None | None found |

## The results

### 1. Wild-matching Ramsey numbers of cycles
Folder: [wild-ramsey](wild-ramsey)

- **Question.** Crawford, Dawkins, Heath, Henderschedt and Schwieder, *Wild-matching Ramsey numbers*, [arXiv:2612.40025](https://arxiv.org/abs/2612.40025) (2026). For cycles C_s and C_t with s ≥ 5 they give only a lower bound for the wild-matching Ramsey number r_M(C_s, C_t).
- **Result.** r_M(C_5, C_t) = t + 1 for every t ≥ 5 ([proof](wild-ramsey/C5_vs_Ct.md)), and r_M(C_6, C_t) = t + 1 for every t ≥ 7 ([proof](wild-ramsey/C6_vs_Ct.md)). The lower bounds are theirs.
- **How it is proved.** By hand for t ≥ 12 (C_5) and t ≥ 13 (C_6). The smaller cases rest on a SAT solver, so they depend on that computation.
- **Lean.** None.
- **Earlier claims.** None found.

### 2. Subcubic spanning trees under an Ore-type condition
Folder: [ore-subcubic-trees](ore-subcubic-trees) · [Proof](ore-subcubic-trees/proof.md)

- **Question.** Wang and Wu, *Subcubic spanning trees with a prescribed set of odd-degree vertices*, [arXiv:2612.41223](https://arxiv.org/abs/2612.41223) (2026), Question 4.2. They ask whether an extra degree assumption in their theorem can be dropped.
- **Result.** Yes. Let G have n ≥ 2 vertices, with d(x) + d(y) ≥ n + 1 for all distinct nonadjacent x and y. Then for every nonempty vertex set S of even size, G has a spanning tree with degree 1 or 3 at each vertex of S and degree 2 everywhere else.
- **Depends on.** Sections 2 and 3 of the Wang–Wu paper, itself an unreviewed preprint when this was written.
- **Lean.** Partial: the insertion lemma and some counting steps. The theorem as a whole is **not** checked in Lean.
- **Earlier claims.** None found.

### 3. Algebraic connectivity and far-apart vertices
Folder: [algebraic-connectivity-eccentricity](algebraic-connectivity-eccentricity) · [Proof](algebraic-connectivity-eccentricity/proof.md)

- **Question.** Barrett, Evans, Hall and Kempton, *New conjectures on algebraic connectivity and the Laplacian spread of graphs*, [arXiv:2201.04225](https://arxiv.org/abs/2201.04225) (2022), Conjecture 1. It gives a lower bound for the algebraic connectivity of a graph in terms of the number of vertices of eccentricity at least 3.
- **Result.** The conjecture is true (Theorem 1). For connected graphs with at least one such vertex, the graphs attaining the bound are also described exactly (Theorem 2).
- **Lean.** Theorem 1 is fully checked, using the definitions and statement from [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures). Theorem 2 is a hand proof only.
- **Earlier claims. Priority is unsettled.** Zenodo record [25123330](https://zenodo.org/records/25123330) (Z. He, 2026), "Algebraic connectivity from eccentricity counts: a quadratic bound and balanced minimizers", has a title matching both theorems. Zenodo deleted it on 18 December 2026, marked as spam, before this proof was written. Its content could not be read, so we do not know whether it held a correct proof. [Gausz/behk-conjecture1](https://github.com/Gausz/behk-conjecture1) had earlier checked the bound by computer for n ≤ 12 and conjectured the equality case.

### 4. Cops and Attacking Robbers ratios
Folder: [cops-attacking-robbers-ratios](cops-attacking-robbers-ratios) · [Proof](cops-attacking-robbers-ratios/proof.md)

- **Question.** Brendle, Lacaze-Masmonteil and Ueckerdt, *The game of Cops and Attacking Robbers: when the cops need backup*, [arXiv:2612.35905](https://arxiv.org/abs/2612.35905) (2026), Question 7.3. Here c(G) is the usual cop number, and cc(G) is the cop number when the robber can attack. They ask whether the ratios cc(G)/c(G) are dense in [1, 2].
- **Result.** A stronger, exact form: the ratios are exactly the rational numbers in [1, 2]. For all k ≥ 2 and 1 ≤ j ≤ k − 1 there is a connected graph with c = k and cc = k + j.
- **Depends on.** The source paper's proof that its graphs have no 4-cycle, and its Theorem 3.8 for ratio 2.
- **Lean.** None.
- **Earlier claims.** The density question itself was **already answered** in two GitHub write-ups: `pranavbijwe/brendle-cops-attacking-robbers-dense-ratios` and `blakestone-x/math`. Neither claims exact values, and we found no earlier claim of the exact form.

### 5. The distance eigenvalue −1 of a family of trees
Folder: [tree-distance-eigenvalue-minus-one](tree-distance-eigenvalue-minus-one) · [Proof](tree-distance-eigenvalue-minus-one/proof.md)

- **Question.** Zhang and Lin, *Graphs with three distinct distance eigenvalues*, [arXiv:2112.10375](https://arxiv.org/abs/2112.10375) (2021), end of Section 4. The family T(4n+2) consists of the trees built from a single edge by repeatedly attaching a 4-vertex path by one of its ends. They ask whether −1 always has multiplicity one as an eigenvalue of the distance matrix.
- **Result.** Yes, for every tree in the family.
- **Lean.** The full result is checked, for matrices defined recursively. That these are the trees' adjacency and distance matrices is not proved in Lean. A script checks it on random trees.
- **Earlier claims.** None found. The journal version of the paper was not read, so we have not confirmed that it leaves the question open.

### 6. The Nath–Paul conjecture
Folder: [nath-paul-distance-laplacian](nath-paul-distance-laplacian) · [Proof](nath-paul-distance-laplacian/proof.md)

- **Question.** Nath and Paul, *On the distance Laplacian spectra of graphs*, Linear Algebra Appl. 460 (2014) 97–110, in the precise form given by Bapat, [arXiv:1411.0210](https://arxiv.org/abs/1411.0210) (2014). They conjecture that for a tree, an eigenvector for the largest distance Laplacian eigenvalue has the same monotone structure as a Fiedler vector. Bapat proved it for paths.
- **Result.** True for every tree on at least 3 vertices, and for every eigenvector of that eigenvalue.
- **Lean.** None. This is a hand proof, supported by numerical checks on all trees with up to 15 vertices.
- **Earlier claims.** None found for the full statement. Gupta, Lather and Balaji (Arch. Math. 126 (2026) 483–491) proved a weaker connectivity property.

### 7. Bapat's monotonicity conjectures
Folder: [bapat-monotone-laplacian-conjectures](bapat-monotone-laplacian-conjectures) · [Write-up](bapat-monotone-laplacian-conjectures/writeup.md)

- **Question.** Bapat, *Monotonicity properties of certain Laplacian eigenvectors associated with trees*, [arXiv:1411.0210](https://arxiv.org/abs/1411.0210) (2014), Conjectures 1 and 2. They extend the same monotone structure to more general matrices attached to a tree.
- **Result.** Both are false in general, already for the star on 4 vertices. This does not conflict with result 6, which is the special case of the distance matrix.
- **Lean.** Both 4-vertex counterexamples are fully checked. A second, 11-vertex counterexample is checked by an exact-arithmetic script, not in Lean.
- **Earlier claims.** None found.

### 8. Adding an arc to a digraph
Folder: [distance-laplacian-digraph-arc-addition](distance-laplacian-digraph-arc-addition) · [Write-up](distance-laplacian-digraph-arc-addition/writeup.md)

- **Question.** Hogben and Reinhart, *Spectra of variants of distance matrices of graphs and digraphs: a survey*, [arXiv:2103.00647](https://arxiv.org/abs/2103.00647) (2021), Question 8.12. Adding an edge to a graph never increases the spectral radius of its distance Laplacian. They ask whether the same holds for adding an arc to a digraph.
- **Result.** No. This is a modest result: a single 4-vertex digraph where adding one arc raises the spectral radius from 8 to 7 + √3 ≈ 8.73.
- **Conflict with the survey.** The survey says the answer is yes for digraphs with at most five vertices, citing earlier computer checks. Our exhaustive computation disagrees: 504 of the 7,440 possible arc additions on 4 labelled vertices increase the spectral radius. We do not know the reason for the difference.
- **Lean.** The counterexample is checked. That the equations used for the distance matrices determine shortest-path distances is a standard fact, stated but not proved in Lean.
- **Earlier claims.** None found. The published journal version was not read, so the question may have been reworded or corrected there.

### 9. Trees with few distinct level eigenvalues
Folder: [level-matrix-distinct-eigenvalues](level-matrix-distinct-eigenvalues) · [Write-up](level-matrix-distinct-eigenvalues/writeup.md)

- **Question.** Dossou-Olory, *The level matrix of a tree and its spectrum*, [arXiv:2309.11194](https://arxiv.org/abs/2309.11194) (2023), Question 1. The level matrix of a rooted tree records the differences between the levels of its vertices. The paper asks for conditions on the number of distinct nonzero eigenvalues, and whether the rooted trees with exactly k distinct eigenvalues can be characterised for k > 3.
- **Result.** A partial answer: complete lists of the rooted trees with exactly 3 and exactly 4 distinct level eigenvalues. Every nonzero level eigenvalue is also shown to have multiplicity at most 2. The question for general k stays open.
- **How it is proved.** By hand, with some of the algebra (Gröbner bases) done by computer.
- **Lean.** Only the spectra of two special trees, on 6 and 10 vertices. The classification itself is **not** checked in Lean.
- **Earlier claims.** The paper also says that the rooted star is the only tree with exactly two distinct nonzero level eigenvalues, which is false. That was **already pointed out** in [google-deepmind/formal-papers-2023](https://github.com/google-deepmind/formal-papers-2023). No earlier classification was found.

### 10. Two binary tree patterns
Folder: [binary-tree-patterns-wilf-equivalence](binary-tree-patterns-wilf-equivalence) · [Write-up](binary-tree-patterns-wilf-equivalence/writeup.md)

- **Question.** Gregor, Mütze and Namrata, *Combinatorial generation via permutation languages. VI. Binary trees*, [arXiv:2306.08420](https://arxiv.org/abs/2306.08420) (2023), Table 3 and Sections 8 and 9. They ask for a bijection between the binary trees avoiding the pattern (31245, 0-1-) and those avoiding (31245, 1-0-). They had checked by computer, for up to 12 nodes, that the two counts match.
- **Result.** For every n, equally many binary trees with n nodes avoid each pattern. Both counts are given by the sequence [OEIS A176677](https://oeis.org/A176677), shifted by one. The proof is by counting, so it does not give the explicit bijection the authors would like.
- **Lean.** The equality of the counts and the recursion they satisfy are fully checked, from the definition of pattern containment. Lean uses the non-contiguous reading of the "-" entries. The paper says that either reading gives the same trees.
- **Earlier claims. Priority is unsettled.** A Zenodo record (Z. He, 2026, doi 10.5281/zenodo.24798695), "Two tree-to-path bijections for binary pattern avoidance", may have addressed these patterns. Zenodo removed it on 18 December 2026 as spam, before this proof was written. Its content could not be read, so we do not know whether it held a proof. No other earlier proof was found.

### 11. Permutations with few inversions
Folder: [few-inversions-conjecture-15](few-inversions-conjecture-15) · [Write-up](few-inversions-conjecture-15/writeup.md)

- **Question.** Claesson, Franklín and Steingrímsson, *Permutations with few inversions*, Electron. J. Combin. 30(4) (2023), P4.7, Conjecture 15. The conjecture is not in the arXiv version. Let I_n(k) be the number of permutations of n elements with k inversions. For each i ≥ 1, the conjecture relates the generating function of the numbers I_n(n+i) to that of the numbers I_n(n), up to a correction given by a polynomial of degree 3i − 2. The authors checked it for i ≤ 50.
- **Result.** The conjecture is true for every i ≥ 1, with an explicit formula for the polynomial.
- **How it is proved.** By hand, using Euler's product and the Lagrange inversion formula. A script compares the formula with exact counts for i ≤ 15.
- **Lean.** None.
- **Earlier claims.** None found. The method is close to standard techniques, so the argument may already be known to experts.

### 12. Bijections of p-element subsets
Folder: [p-subset-bijections-fixed-intersection](p-subset-bijections-fixed-intersection) · [Write-up](p-subset-bijections-fixed-intersection/writeup.md)

- **Question.** Gruslys, *Degrees in oriented hypergraphs and sparse Ramsey theory*, [arXiv:1311.7082](https://arxiv.org/abs/1311.7082) (2013), Question 24, repeated in his Cambridge thesis (2018). Take all p-element subsets of an r-element set and permute them. For which r and p must some two distinct subsets keep the same intersection size? Gruslys proved that this holds when r is at least a large constant times p².
- **Result.** A partial answer. It holds whenever r ≥ 3p − 1 (and, by taking complements, whenever r ≤ (3p + 1)/2), and for every r when p or r − p is at most 8. The range between these bounds is still open when both p and r − p are at least 9.
- **How it is proved.** The bound r ≥ 3p − 1 is proved by hand. The remaining cases with p ≤ 8 are computer-assisted: a script finds a certificate for each one and verifies it in exact arithmetic.
- **Lean.** None.
- **Earlier claims.** None found.

### 13. Sandpile group of a cycle of cliques
Folder: [sandpile-cycle-of-cliques](sandpile-cycle-of-cliques) · [Write-up](sandpile-cycle-of-cliques/writeup.md)

- **Question.** Tamimi, *The Sandpile & Smith Groups of Certain Classes of Graphs*, PhD thesis, University of Essex (2022), Conjecture 4.4.2. Glue a separate copy of the complete graph K_n onto each edge of a cycle of length r. The conjecture gives an exact formula for the sandpile group of the resulting graph.
- **Result.** The conjecture is true for all r, n ≥ 3: the group is (ℤ/n)^(r(n−2)−2) ⊕ ℤ/(2rn).
- **How it is proved.** By hand. Direct computation agrees with the formula for all r and n from 3 to 9.
- **Source not read.** The thesis could not be opened, so the wording of the conjecture comes from a catalogue of open problems, and any partial results in the thesis were not checked.
- **Lean.** None.
- **Earlier claims. Priority is unsettled.** Zenodo record 25040136 (Z. He, 2026), "Critical groups of complete-graph tiles on a cyclic spine", has a title matching this question. Zenodo removed it on 18 December 2026 as spam, before this proof was written. Its content could not be read, so we do not know whether it held a proof.

### 14. Distance-critical graphs
Folder: [distance-critical-nonhamiltonian-complement](distance-critical-nonhamiltonian-complement) · [Write-up](distance-critical-nonhamiltonian-complement/writeup.md)

- **Question.** Tauscheck, *Generalizations of the Graham–Pollak Tree Theorem*, PhD thesis, University of South Carolina (2024), Question 6.5. A connected graph is distance-critical if deleting any vertex changes the distance between some two of the remaining vertices. What is the smallest distance-critical graph whose complement has no Hamiltonian cycle? The thesis shows that the answer is between 12 and 27 vertices.
- **Result.** A partial answer: an explicit example with 17 vertices, so the smallest one has between 12 and 17. The exact minimum is still open.
- **How it is proved.** By hand, and a script confirms both properties of the graph. A separate computer search found no example on 13 or 14 vertices of one particular kind (diameter 2, with a clique on more than half the vertices). That does not rule out other small examples.
- **Lean.** None.
- **Earlier claims.** None found.

### 15. Scheduling with k rejections
Folder: [k-rejection-scheduling-np-hardness](k-rejection-scheduling-np-hardness) · [Write-up](k-rejection-scheduling-np-hardness/writeup.md)

- **Question.** Yang, *Solutions to sequencing and bargaining games*, PhD thesis, University of Twente (2021), Conjecture 3.1. Jobs run on one machine, exactly k of them must be rejected, and rejecting a job costs an amount proportional to its weight. The conjecture says that finding the cheapest schedule is weakly NP-hard, and says the same of a second problem, with a "0-1 learning function".
- **Result.** The k-rejection half is true: the problem is NP-hard, and it can be solved in pseudo-polynomial time. The learning-function half is still open.
- **How it is proved.** By hand, with a reduction from the Partition problem. A script confirms the reduction in exact arithmetic on 40 small instances.
- **Lean.** None.
- **Earlier claims.** None found.

### 16. Worst-case divergence from exponential families
Folder: [rauh-exponential-family-divergence](rauh-exponential-family-divergence) · [Write-up](rauh-exponential-family-divergence/writeup.md)

- **Question.** Rauh, *Optimally approximating exponential families*, Kybernetika 49(2) (2013), Conjecture 5.4 (Conjecture 29 in [arXiv:1111.0483](https://arxiv.org/abs/1111.0483)). How well can a k-dimensional exponential family approximate every probability distribution on N states? The conjecture gives the smallest possible worst-case divergence as log⌈N/(k+1)⌉, and also describes certain families that attain it.
- **Result.** The numerical part is true: the value is log⌈N/(k+1)⌉ for all 0 ≤ k < N. The second part, on which families attain it, is still open.
- **How it is proved.** By hand, using Tverberg's theorem. A numerical check on 300 random families agrees.
- **Lean.** None.
- **Earlier claims. Priority is unsettled.** Zenodo record 24777358 (Z. He, 2026), "Minimax KL approximation and Rauh's Conjecture 5.4", names this conjecture in its title. Zenodo removed it on 18 December 2026 as spam, before this proof was written. Its content could not be read, so we do not know whether it held a proof.

### 17. A beta-function inequality
Folder: [ppr-beta-inequality](ppr-beta-inequality) · [Write-up](ppr-beta-inequality/writeup.md)

- **Question.** Jain et al., *PAC Mode Estimation using PPR Martingale Confidence Sequences*, AISTATS 2022, [arXiv:2109.05047](https://arxiv.org/abs/2109.05047), Appendix C.2. The authors compare two stopping rules for finding the most common outcome of a random source. Their claim that one never stops later than the other rests on an inequality between beta functions, which they checked by computer for values up to 200 and conjectured in general.
- **Result.** The inequality is true in general, and strict. Together with the authors' own reduction, which was read but not rechecked in detail, this completes their comparison.
- **How it is proved.** By hand. A high-precision numerical check of 63,180 cases agrees.
- **Lean.** None.
- **Earlier claims.** None found.

### 18. Representation number of king graphs
Folder: [king-graph-representation-number](king-graph-representation-number) · [Write-up](king-graph-representation-number/writeup.md)

- **Question.** Kitaev and Pyatkin, *On the representation number of chessboard graphs*, Acta Informatica (2026), [arXiv:2609.22311](https://arxiv.org/abs/2609.22311). In the king graph, the squares of an m × n board are joined when a chess king can move between them. The representation number is the smallest k for which the graph can be encoded by a word using every vertex exactly k times, with two vertices alternating exactly when they are joined. The authors proved that it is 3 for boards with 3 or 4 rows, and left larger boards open.
- **Result.** A partial answer: it is 3 for every board whose shorter side is between 3 and 16, whatever the longer side. Boards with both sides at least 17 are still open.
- **How it is proved.** Computer-assisted. A hand proof shows that one finite certificate for a given number of rows is enough for every length. The case of 15 rows follows from 16 by removing a row. The certificates were found with a SAT solver, are included here, and are checked by a separate script. The lower bound is the authors'.
- **Lean.** None.
- **Earlier claims.** None found.

### 19. Representation number of toroidal grids
Folder: [toroidal-grid-representation-number](toroidal-grid-representation-number) · [Write-up](toroidal-grid-representation-number/writeup.md)

- **Question.** Alshammari, Kitaev and Pyatkin, [arXiv:2507.16469](https://arxiv.org/abs/2507.16469) (2025), Conjecture 1. A toroidal grid is an m × n grid whose opposite edges are joined up. The conjecture says that its representation number (defined under result 18) is at least 4 whenever m, n ≥ 3 and m + n ≥ 8.
- **Result.** The conjecture is false. The representation number is 3 for every grid with 3 rows, and for every grid with 4 rows and at least 6 columns. The smallest counterexample is 3 × 5. The general case with both sides at least 5 is open, although the conjecture also fails for 5 × 6, 5 × 7 and 6 × 6.
- **How it is proved.** Explicit words that repeat a fixed block, with a hand proof that checking finitely many lengths is enough, and a computer check of those lengths. The lower bound of 3 was already known.
- **Lean.** Six explicit counterexamples are checked: 3 × 5, 3 × 6, 3 × 7, 3 × 8, 4 × 6 and 4 × 7. The infinite families are not.
- **Earlier claims.** None found.

### 20. Counting king permutations
Folder: [king-permutations-321-baxter](king-permutations-321-baxter) · [Write-up](king-permutations-321-baxter/writeup.md)

- **Question.** Li and Kitaev, *King permutations and partially ordered patterns*, Integers (2026), paper A59. A king permutation has no two neighbouring entries that are consecutive numbers. The authors ask for the number of king permutations that avoid the pattern 321 (equivalently 123), and for the number that are Baxter permutations.
- **Result.** An explicit generating function for each of the two counts.
- **How it is proved.** By hand, with inclusion and exclusion over runs of consecutive entries. Direct counts agree up to length 24 for the first question and length 12 for the second.
- **Lean.** None.
- **Earlier claims. Priority is unsettled.** Zenodo record 24700481 (Z. He), "Marked bonds and exact enumeration of four classes of king permutations", has a title that suggests the same method. Zenodo removed it on 18 December 2026 as spam, before this proof was written. Its content could not be read, so we do not know whether it held a proof.

### 21. Billiard orbits in fat hooks
Folder: [fat-hook-billiard-orbits](fat-hook-billiard-orbits) · [Write-up](fat-hook-billiard-orbits/writeup.md)

- **Question.** Hemmer, *Billiard orbits in Young diagrams*, [arXiv:2609.16533](https://arxiv.org/abs/2609.16533) (2026), Problem 7.3. A ball travels diagonally inside a "fat hook", an L-shaped region made of m rows of length a above n rows of length b. Is there an explicit formula for the number of closed paths?
- **Result.** A partial answer. The number of paths equals the number of cycles of a simple explicit permutation of m + n points, so it can be computed in about m + n steps however long the rows are. This gives closed formulas in four families of cases. A closed formula for the remaining cases is still open.
- **How it is proved.** By hand, by cutting the region along a line and unfolding the paths. A script confirms the results on 27,840 fat hooks, using Hemmer's own formula for comparison.
- **Lean.** None.
- **Earlier claims.** None found.

### 22. Representation number of bishop graphs
Folder: [bishop-graph-representation-number](bishop-graph-representation-number) · [Write-up](bishop-graph-representation-number/writeup.md)

- **Question.** Kitaev and Pyatkin, [arXiv:2609.22311](https://arxiv.org/abs/2609.22311) (2026), the same paper as result 18. In the bishop graph, two squares are joined when they lie on a common diagonal. The authors left its representation number open for boards with at least 4 rows and 4 columns.
- **Result.** A partial answer: it is 3 for every board with four rows and at least four columns. Larger boards are still open in general.
- **How it is proved.** Computer-assisted, with the method of result 18: one finite certificate, found with a SAT solver and checked by a separate script, covers every length. The lower bound is the authors'.
- **Lean.** None.
- **Earlier claims.** None found for this result. An earlier GitHub write-up (RyGuy108/conjecture-lab, December 2026) gives general bounds, which for four rows leave the value open.

## Rerunning the checks

**Lean.** The files need [Mathlib](https://github.com/leanprover-community/mathlib4) at the matching tag:

| File | Lean and Mathlib version |
|---|---|
| `algebraic-connectivity-eccentricity/AlgebraicConnectivity.lean` | v4.36.0 |
| `tree-distance-eigenvalue-minus-one/TreeMinusOne.lean` | v4.36.0 |
| `bapat-monotone-laplacian-conjectures/BapatCounterexample.lean` | v4.36.0 |
| `distance-laplacian-digraph-arc-addition/DLDigraph.lean` | v4.36.0 |
| `level-matrix-distinct-eigenvalues/LevelSpectrum.lean` | v4.36.0 |
| `binary-tree-patterns-wilf-equivalence/TreePatterns.lean` | v4.36.0 |
| `ore-subcubic-trees/lean/Insertion.lean` and `Counting.lean` | v4.38.0-rc2 |

In a Mathlib checkout at that tag, run `lake exe cache get`, then `lake env lean <path to file>`. `toroidal-grid-representation-number/lean/TorusWords.lean` does not need Mathlib: run `lean TorusWords.lean` (checked with v4.36.0). None of the files uses `sorry`, and the axioms used are only `propext`, `Classical.choice` and `Quot.sound`.

**Python.** Install the packages with `pip install numpy scipy networkx sympy mpmath python-sat`, then run each script from inside its own folder. To reproduce the saved outputs, use `python3 check.py 10` in `binary-tree-patterns-wilf-equivalence` and `python3 check.py 15 80` in `few-inversions-conjecture-15`. In `distance-critical-nonhamiltonian-complement`, the search is `python3 sat_search_diam2_clique.py 13 14`. In `king-graph-representation-number`, `python3 check_certificate.py cert_m*.json` checks the certificates, and `python3 verify.py 5 cert_m14.json` builds the words for one of them up to 5 columns. In `toroidal-grid-representation-number`, run `python3 check_words.py word_*.txt` and `python3 family.py 7 60`. In `fat-hook-billiard-orbits`, run `python3 check.py 8 30`. In `bishop-graph-representation-number`, run `python3 verify.py 10 cert_m4.json`. In `king-permutations-321-baxter`, run `python3 check_formulas.py` and `python3 count_321_king.py 17`. `nath-paul-distance-laplacian/check.py` also needs `nauty-gentreeg` from [nauty](https://pallini.di.uniroma1.it/), `sandpile-cycle-of-cliques/check.gp` runs in [PARI/GP](https://pari.math.u-bordeaux.fr/), and the two C++ programs in `ore-subcubic-trees` read graphs produced by nauty's `geng`.

## Open to collaborating

Collaborators are welcome, especially for:

- **Checking proofs.** If you work in one of these areas, comments and corrections on any of the write-ups would help.
- **Lean versions.** Results 1, 4, 6, 11 to 18 and 20 to 22 have no Lean proof yet, and results 2, 9 and 19 are only partly covered.
- **New problems.** Suggestions of open questions that look approachable.

To get in touch, open an issue in this repository and say which result or problem it is about.

## Credit

The definitions and the statement of result 3 in `AlgebraicConnectivity.lean` come from [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures), which is released under the Apache License 2.0. The questions and conjectures belong to the authors cited above, who have not been involved in or endorsed this work.
