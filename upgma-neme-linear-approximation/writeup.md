# UPGMA is within a factor n/2 of the minimum NEME score

**AI-assisted proof (Claude)**

## The question

V. Moulton, A. Spillner and T. Wu, "UPGMA and the normalized equidistant minimum evolution problem" (arXiv 1704.00497; Theoret. Comput. Sci., 2018), Section 7:

> "A concrete conjecture we have in this direction is that UPGMA always generates a tree whose NEME score is within a factor in O(n) of the minimum score."

Their Lemma 9 shows that the factor can be as large as n/4. Their Lemma 1(iii) gives n²/4 for any tree.

## Result

The conjecture is settled with factor n/2, by a short argument. Together with the paper's Lemma 9, the best factor lies between n/4 and n/2, so it is of order n. Non-negativity of D is needed (step (f)).

**Theorem.** Let D be a non-negative dissimilarity on X, with |X| = n ≥ 2. Let T be any tree that UPGMA can return on D, whatever the tie-breaking. Then

  σ\_D(T) ≤ (n/2) · min{σ\_D(T′) : T′ ∈ R\_X}.

With Lemma 9, the best factor lies between n/4 and n/2.

## Proof

UPGMA makes n − 1 merges. At step t it merges clusters P\_t and Q\_t whose average dissimilarity h\_t is the least among the current pairs of clusters.

**(a) The score of T is Σ\_t h\_t / 2.** By formula (4), the branching vertex created at step t contributes half the average of D over P\_t × Q\_t, which is h\_t / 2.

**(b) The heights never decrease: h\_1 ≤ h\_2 ≤ … .** After P and Q merge at height h, for any other cluster R,

  avg(P ∪ Q, R) = (|P|·avg(P, R) + |Q|·avg(Q, R)) / (|P| + |Q|) ≥ h.

Averages between untouched clusters were already at least h. Also h\_1 ≥ 0, because D ≥ 0.

**(c) Every pair is counted once.** Each pair {x, y} lies in P\_t × Q\_t for exactly one t. So M := Σ\_{x,y} D(x, y) equals Σ\_t h\_t w\_t, with w\_t = |P\_t||Q\_t|.

**(d) The last k merges cover at least nk/2 pairs.** Just before the last k merges there are k + 1 clusters, of sizes s\_i summing to n. The last k merges cover the pairs between different clusters. With each s\_i ≥ 1, there are at least k(n − k) + k(k − 1)/2 = k(n − (k+1)/2) ≥ nk/2 of them, because k ≤ n − 1.

**(e) Abel summation.** Put W\_s = Σ\_{t ≥ s} w\_t and h\_0 = 0. Then

  M = Σ\_s (h\_s − h\_{s−1}) W\_s ≥ Σ\_s (h\_s − h\_{s−1}) · (n/2)(n − s) = (n/2) Σ\_t h\_t = n · σ\_D(T).

The inequality holds because each increment h\_s − h\_{s−1} is ≥ 0 by (b). The (n − s) is the number of merges from s to the end.

**(f) The optimum is at least 2M/n².** By the paper's Lemma 1(ii), every coefficient α^{T′}\_{xy} is ≥ 2/n² for every T′ ∈ R\_X, binary or not. Since D ≥ 0, σ\_D(T′) ≥ 2M/n².

Combining (e) and (f): σ\_D(T) ≤ M/n ≤ (n/2) · σ\_D(T′). ∎

## Checks (computed)

`check.py` draws 3,000 random dissimilarities, with n from 3 to 9, including 0/1 and heavy-tailed entries. For each it finds the exact binary optimum by a dynamic programme over subsets and runs UPGMA with random tie-breaking. The bound n/2 always held. The worst ratios found were 1.0, 1.56, 1.67, 1.91, 2.0, 2.11, 2.19 for n = 3 to 9.


## Lean proof (complete)

`lean/NemeAllTrees.lean` (1,203 lines, sha256 e0f30026…) compiles against Mathlib with the standard axioms only: no sorry and no native\_decide. It contains the Lean file of the companion result [The safety radius of NEME tends to 0](../neme-safety-radius-tends-to-zero/writeup.md), unchanged, plus a section on general rooted trees.

**Shared definitions**
- Trees are rooted, with leaves in ℕ, and a weighting gives the heights of the branching vertices.
- Edge weights are height differences. The edge above the top vertex has weight minus the top height.
- The induced distance is twice the height of the last common ancestor.
- The score is the length at the least-squares weighting.

**General rooted trees**
- `MT` allows vertices with any number k ≥ 2 of children. `WFm` requires at least two children per vertex and disjoint leaf sets for the children.
- `mformula1`: a vertex with k children is counted k − 1 times in the length.
- `mlsw_min`: half the average distance over the pairs whose last common ancestor is the vertex minimises least squares.
- `mscore_node` gives formula (3): a vertex contributes (k − 1)·Σ D / (2·#pairs), summing over its pairs of leaves.
- `four_card_CP` and `minner_le` give Lemma 1(ii): every coefficient is at least 2/n².
- `mscore_toM`: a binary tree, seen as a general tree, has its binary score (the case k = 2).

**UPGMA**
- UPGMA is defined as a process (`Run`). It starts from the singletons and merges any two distinct clusters whose average distance is least among all pairs; every tie-breaking is allowed.
- Reducibility (`avg_node_ge`), the pair count (`pairs_bound`) and the Abel-summation invariant (`key`) are proved from that definition.

**Headline: `Neme.upgma_factor_all_trees`.** For n ≥ 2, every non-negative symmetric D, every tree U that UPGMA can output on the leaves {0,…,n−1}, and every rooted tree T on the same leaves (vertices with any number of children allowed), score(U) ≤ (n/2)·score(T). The binary-only version `Neme.upgma_factor` is also in the file.

## Notes

- In the hierarchical-clustering literature, Cohen-Addad, Kanade, Mallmann-Trenn and Mathieu (arXiv 1704.02147) and arXiv 2111.06863 study other cost functions (of Dasgupta and Moseley–Wang type) and do not treat this objective. Moseley–Wang (2017) was not read in full.
- The journal version (Theoret. Comput. Sci. 721, 2018) could not be opened, so its wording of the conjecture is unchecked; the quote is from arXiv.
- The proof uses the paper's formulas (3) and (4) and its Lemma 1(ii); the Lean file proves all three from the least-squares definition.
- No earlier answer was found. Searched: GitHub issues, READMEs and code by arXiv id; collections of AI-written results; the 18 OpenAlex citers of the journal version (all applied uses of UPGMA).
