# The octahedron answers Mandelshtam's questions on pattern-avoiding representations of circle graphs (and the six-vertex graphs with no 132- or 123-avoiding representant)

**AI-assisted proof (Claude)**

## Questions

A word $`w`$ over the vertex set of a graph $`G`$ *represents* $`G`$ if every vertex occurs in $`w`$, and two distinct vertices $`x,y`$ are adjacent exactly when $`x`$ and $`y`$ alternate in $`w`$ (deleting all other letters leaves no two equal neighbouring letters). Vertices are labelled $`1,\dots,n`$. $`G`$ is \*132-representable\* (\*123-representable\*) if, for some labelling, some word avoiding the pattern 132 (123) represents it.

1. Mandelshtam, *On graphs representable by pattern-avoiding words*, Discuss. Math. Graph Theory 39 (2019), arXiv 1608.07614, Section 6. Question 1: "Is the disjoint union of two complete graphs of size 4 the smallest non-132-representable circle graph?" Question 2: "Is the star on 7 vertices the smallest non-123-representable circle graph?" The published version (DMGT 39 (2019) 375–389, Section 6) keeps Question 1 word for word but has a different Question 2 ("Can all 123-representable graphs be 2-uniformly representable?", not treated here). The star question is in the arXiv version only.
2. Gao, Kitaev and Zhang, *On 132-representable graphs*, Australas. J. Combin. 69 (2017), arXiv 1602.08965, end of the paper: "Is the wheel graph $`W_5`$ the only non-132-representable graph on six vertices?" The same question appears in Kitaev's survey (arXiv 1705.05924, Section 4.1).

**This second question was already answered by its own paper.** Just before it, Gao, Kitaev and Zhang note that the prisms $`Pr_n`$, $`n\ge 3`$, are word-representable but not 132-representable ("The latter follows from Theorems 2.2 and 3.4": prisms are not circle graphs, and every 132-representable graph is one). The triangular prism $`Pr_3`$ has six vertices, so the answer is no. The survey repeats that no prism is 132-representable. The prism does not answer Mandelshtam's questions, which ask about circle graphs. Our contribution to the second question is only the complete list of non-132-representable graphs on six vertices, which is computed and not in Lean.

## Answers

**Theorem.** All graphs on at most 5 vertices are both 132- and 123-representable. On 6 vertices:

* exactly four graphs are not 132-representable: $`W_5`$, the triangular prism $`K_3\square K_2`$, $`K_{3,3}`$ and the octahedron $`K_{2,2,2}`$;
* exactly four graphs are not 123-representable: $`W_5`$, the triangular prism, $`K_{2,4}`$ and $`K_{2,2,2}`$.

$`W_5`$ and the prism are not circle graphs. $`K_{3,3}`$, $`K_{2,4}`$ and $`K_{2,2,2}`$ are circle graphs. So:

* Mandelshtam's Question 1 has answer **no**: $`K_{3,3}`$ and $`K_{2,2,2}`$ are non-132-representable circle graphs on 6 vertices. Since every graph on 5 vertices is 132-representable, 6 is the smallest order.
* Mandelshtam's Question 2 has answer **no**: $`K_{2,4}`$ and $`K_{2,2,2}`$ are non-123-representable circle graphs on 6 vertices, and 6 is again the smallest order.
* Gao–Kitaev–Zhang's question: besides $`W_5`$ and the prism (already known, see above), $`K_{3,3}`$ and $`K_{2,2,2}`$ are not 132-representable, and there are no others.

Also, $`K_{3,3}`$ is 123-representable but not 132-representable, and $`K_{2,4}`$ is 132-representable but not 123-representable.

## Proof

The proof is a finite computer search, reduced by a published lemma.

**Reduction (published).** If $`G`$ is 132-representable, some 132-avoiding word with every letter occurring at most twice represents it (Gao–Kitaev–Zhang, Theorem 3.4). The same holds for 123 (Mandelshtam, Theorem 3.4). For the graphs that matter here, every vertex has degree at least 2. Then the short Theorem 3.1 of each paper already forces at most two copies of every letter in *every* pattern-avoiding representant. Proof: if $`x`$ occurred three times, two of its neighbours $`a,b`$ would each occur between consecutive copies of $`x`$, and then all six orderings of $`\{x,a,b\}`$ occur as subsequences, including the forbidden pattern.

**Search.** We list every word over $`\{1,\dots,6\}`$ in which each letter occurs once or twice and the pattern is avoided. This is a depth-first search that rejects a letter as soon as it completes the pattern. It visits 333,101 prefixes and finds 208,012 complete words for each pattern. We then take the represented graphs up to isomorphism (nauty `labelg`). This yields 152 of the 156 graphs on 6 vertices for 132, and 152 for 123. For $`n=5`$ all 34 graphs occur.

**Checks.**

* For $`n=5`$, an independent brute force over all multiset permutations, with no pruning, gives the same graph sets as the pruned search.
* An independent CP-SAT model (letter positions $`f_x\le s_x`$, alternation and pattern constraints written directly, over every labelling) agrees. $`K_{3,3}`$ is infeasible for 132 and feasible for 123. $`K_{2,4}`$ is the reverse. $`K_{2,2,2}`$ is infeasible for both. $`K_{1,5}`$, $`C_6`$ and $`K_6`$ are feasible for both.
* The same alternation code, applied to 2-uniform words, counts the circle graphs as 1, 2, 4, 11, 34, 154, 978 for $`n=1,\dots,7`$, matching OEIS A156809.
* Consistency with Mandelshtam: $`K_{1,6}`$ is a 7-vertex circle graph that is not 123-representable (Mandelshtam's result), and $`K_{1,5}`$ is 123-representable.
* On 7 vertices, 57 circle graphs are not 132-representable and 38 are not 123-representable (of 978 circle graphs).

Scripts are in [scripts/](scripts/). `wenum.py n pat` runs the search, `circ.py n` lists circle graphs, `brute.py` is the unpruned check and `indep2.py` is the CP-SAT check.

## Status and Lean

**Lean (complete for Mandelshtam's two questions).** The file is [lean/OctahedronPatterns.lean](lean/OctahedronPatterns.lean) (345 lines). It uses Lean 4.36 with Mathlib, uses only the standard axioms (propext, Classical.choice, Quot.sound) and no `native_decide`. It proves:

* `PatRep.oct_not_132 : ¬ Rep p132 oct`, `PatRep.oct_not_123 : ¬ Rep p123 oct`: under every labelling, no 132-avoiding (resp. 123-avoiding) word represents the octahedron $`K_{2,2,2}`$. The definitions follow the papers: every vertex occurs; adjacent iff alternating, where alternating means the word restricted to $`\{x,y\}`$ has no two equal neighbours; the pattern is a length-3 subsequence.
* The "degree at least 2 means at most two copies" lemma is proved in the file (`count_le_two`), for any length-3 pattern, so it is not assumed.
* The search is a depth-first search checked by the kernel (`decide +kernel`), with a soundness proof (`search_sound`).
* `PatRep.oct_circle`: the 2-uniform word 0 1 2 3 4 5 1 0 3 2 5 4 represents $`K_{2,2,2}`$ (parts {0,1}, {2,3}, {4,5}), so it is a circle graph.

These three facts settle both of Mandelshtam's questions: the octahedron is a circle graph on 6 vertices, fewer than the 8 of $`2K_4`$ and the 7 of the star $`K_{1,6}`$, and it is neither 132- nor 123-representable.

**Computed only, not in Lean:**

* that the lists of four are complete ("exactly four");
* that every 5-vertex graph is representable (so 6 is the smallest order);
* the statements about $`K_{3,3}`$, $`K_{2,4}`$ and the prism.

## Earlier claims

For Gao–Kitaev–Zhang's question, see above: their own remark on prisms already answers it. For Mandelshtam's questions, none found. Checks:

* All 6 citers of Gao–Kitaev–Zhang and all 13 citers of Mandelshtam (OpenAlex) were looked at. Those on pattern-avoiding representations were read in full text: Kitaev's survey (arXiv 1705.05924, Section 4), Glen–Kitaev–Pyatkin (arXiv 1808.01215), arXiv 2505.05110, arXiv 2601.20490, and Takaoka (arXiv 2308.15904, on the different notion of 12-representability). None treats these questions. The rest are about other topics (Parikh word representable graphs, cube representation). The 2018 survey by Kitaev and Pyatkin was not read in full.
* The published DMGT text of Mandelshtam's paper was read for its questions; the arXiv text and an author copy of Gao–Kitaev–Zhang were read in full.
* arXiv full-text searches ("132-representable", "123-representable", pattern-avoiding word-representable graphs), OEIS, and GitHub issue, code and README searches for these terms and both arXiv ids found nothing relevant.
* Indexes of AI-written preprints and results, and this repository, were also checked.
