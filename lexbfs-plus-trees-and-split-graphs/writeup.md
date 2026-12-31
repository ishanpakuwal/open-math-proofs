# LexBFS⁺ sweeps on split graphs and trees: two questions of Charbit, Habib, Mouatadid and Naserasr

**AI-assisted proof (Claude)**

The conclusion of "A new graph parameter to measure linearity" (arXiv 1702.02133 v5; J. Graph Theory, 2023) asks about two classes outside cocomparability graphs:

> "Outside cocomparability graphs, we wonder if the conjecture holds for split graphs as well. And, although we haven't been able to prove the conjecture for trees, we strongly believe that it holds for trees using BFS only – the lack of cycles on trees implies that every LexBFS is a BFS ordering."

- **Split graphs: no, and LexCycle has no bound.** For every k ≥ 16 there is a connected split graph on 3k vertices whose LexBFS⁺ sweeps, from an explicit start, are periodic with least period exactly 4k (Part 1, [`LexBFSSplitFamily.lean`](lean/LexBFSSplitFamily.lean)). A 12-vertex split graph already has a 3-cycle ([`LexBFSSplit3.lean`](lean/LexBFSSplit3.lean)).
- **Trees: yes.** For every tree and every starting ordering, σ\_5 = σ\_3. The index 3 is sharp (Part 2, [`LexBFSTrees.lean`](lean/LexBFSTrees.lean)).

So the two closing questions come out opposite ways: on trees the sweeps always settle into a 2-cycle, while on split graphs the cycle length is unbounded. All three files are complete in Lean.

# Part 1: split graphs

Charbit et al. wonder whether LexCycle = 2 holds for split graphs. It does not, and LexCycle is not even bounded on connected split graphs.

### Result

**Theorem.** For every k ≥ 16 there is a connected split graph S\_k on 3k vertices with a LexBFS⁺ cycle of length exactly 4k. So LexCycle is unbounded on split graphs.

The graph S\_k has a clique K\_0, …, K\_{k−1} and an independent set X\_0, …, X\_{k−1}, Y\_0, …, Y\_{k−1}. Indices are taken mod k, and:
- X\_i is adjacent to K\_i, K\_{i+3}, K\_{i+5};
- Y\_i is adjacent to K\_i, K\_{i+1}, K\_{i+3}, K\_{i+5}, K\_{i+6}.

Numbering K\_i = i, X\_i = k + i, Y\_i = 2k + i, the start ordering T\_0(k) is, with negative indices read mod k:

X0 K0 K3 K5 Y0 K6 K1 K−2 K4 [K7 … K−8] K−5 K−6 K−7 K2 K−3 K−1 K−4 Y−3 Y−1 Y−5 X−5 Y−6 X−3 Y2 Y3 X3 Y−2 X−2 Y5 Y4 X2 X5 Y1 X1 Y6 X6 Y−4 X−4 Y−8 Y−7 X−7 X4 X−1 [Y7 X7 Y8 X8 … Y−9 X−9] X−8 X−6

Here [K7 … K−8] is K7, K8, …, K\_{k−8}, and the second bracket is Y7, X7, Y8, X8, …, Y\_{k−9}, X\_{k−9}. Let σ\_0 = T\_0(k) and σ\_{i+1} = LexBFS⁺(σ\_i). Then σ\_4 is σ\_0 with every index raised by 1, and σ\_j = σ\_0 exactly when 4k divides j. So the sweeps are periodic from the start, with least period 4k. The orderings for k = 69 and k = 100 are listed in [split-family/T0\_k69\_k100.txt](split-family/T0_k69_k100.txt).

The 12-vertex graph below stays as the smallest example we know of a cycle longer than 2.

### Proof in words

1. **The four orderings.** σ\_1, σ\_2 and σ\_3 have the same shape as σ\_0. Each is a list of about forty single vertices whose indices are fixed or fixed distances from k, plus one long run of clique vertices and one long run of independent vertices. In σ\_0 that run is Y\_j X\_j, for j going up. In σ\_1 and σ\_3 it is Y\_j X\_{j+1}, for j going down. In σ\_2 it is X\_j Y\_{j+1}, for j going up. The Lean file lists them as `P0` to `P4`. For each k, one LexBFS⁺ sweep turns σ\_r into σ\_{r+1} if and only if σ\_{r+1} satisfies a pairwise criterion with respect to σ\_r. For every split σ\_{r+1} = A x B and every u in B, look at the first vertex d of A that is adjacent to exactly one of x and u. If there is one, it must be adjacent to x. If there is none, u must come before x in σ\_r. The criterion determines the sweep.
2. **Deleting one index.** Take an index c in the middle of the runs (8 ≤ c ≤ k − 13 at size k+1). Delete one vertex of each class and renumber each class so that indices above the deleted one drop by 1. This turns σ\_{r+1} at size k+1 into σ\_{r+1} at size k, provided the deleted vertices form one full period of the run. For σ\_0 and σ\_4 delete K\_c, X\_c, Y\_c. For σ\_1 and σ\_3 delete K\_c, Y\_c, X\_{c+1}. For σ\_2 delete K\_c, X\_c, Y\_{c+1}. A uniform deletion would leave two adjacent independent vertices in the wrong order. The previous ordering σ\_r enters the criterion only through the relative order of the pair x, u. So it may be cut with its own pattern, as long as x and u are far from c.
3. **The criterion passes from k to k+1.** Fix a pair x, u at size k+1 and the first separator d. Choose c in {8, 24, 40, 56} at least 8 away from the indices of x, u and d. One of the four always works, and k ≥ 69 makes all four available. All edges go between indices at most 6 apart, so after the deletion every surviving vertex is adjacent to x (or u) exactly as before. The deleted vertices other than d are dropped from the prefix, and d is kept. So the first separator at size k is the image of d, with the same adjacency to x. When there is no separator, the order of x and u in σ\_r is unchanged by the deletion. So the criterion at size k gives it at size k+1. The base case k = 69 (207 vertices) is checked by direct computation, and so is each k from 16 to 68.
4. **Period.** The index shift i ↦ i + 1 is an automorphism of S\_k, and σ\_4 is σ\_0 shifted by 1. LexBFS⁺ commutes with automorphisms, so σ\_{4m+r} is σ\_r shifted by m. Comparing the first entries, X0 and K0 in σ\_0, X−6 and K−1 in σ\_1, X−2 and K3 in σ\_2, and the first and seventh entries in σ\_3, shows that σ\_{4m+r} = σ\_0 forces r = 0 and k | m.

### How it was found

- An exhaustive search over all connected split graphs on up to 7 vertices and all starting orderings ([scripts-split/s.c](scripts-split/s.c)) finds only 2-cycles.
- Hill-climbing ([scripts-split/hc.c](scripts-split/hc.c)) found a 14-vertex split graph with an eventual 6-cycle. Minimising it ([scripts-split/mn.c](scripts-split/mn.c)) gave the 12-vertex 3-cycle below. Further searches found periods 6, 14, 18 and 30.
- A search over circulant split graphs (clique indexed by Z\_k; each independent class attached to K\_{i+s} for a fixed offset set in a window of 7) gave the family above. From random starts its eventual period is 4k for k from 12 to 22 (k = 9 and 10 give k, and k = 11 gives 33). The exact start T\_0(k) was then read off the cycle and checked to satisfy σ\_4 = shift(σ\_0) for every k from 16 to 89 ([split-family/](split-family)).
- None of these graphs is a cocomparability graph (the 12-vertex one has the asteroidal triple 6, 7, 10). Like every split graph they are chordal. The paper's own chordal examples G\_3 (Figure 2) and G\_4 (Figure 3) already have cycle length greater than 2, and unbounded cycle length on general graphs is in our entry on cocomparability graphs ([dusart-habib-lexcycle-cocomparability-counterexample](../dusart-habib-lexcycle-cocomparability-counterexample)). What is new here is the split case and the unbounded cycle length on split graphs.

### The smallest example: 12 vertices, cycle length 3

Vertices 0 to 5 form a clique and vertices 6 to 11 are independent. The neighbours of the independent vertices are:

| vertex | neighbours in the clique |
|---|---|
| 6 | 1, 4 |
| 7 | 0, 2 |
| 8 | 1, 3, 4 |
| 9 | 0, 1, 2 |
| 10 | 2, 3, 5 |
| 11 | 3, 5 |

Start from σ\_0 = 3 2 10 11 7 5 0 8 1 9 4 6. Then:
- σ\_1 = 6 4 1 8 3 0 5 2 9 10 11 7
- σ\_2 = 7 2 0 9 1 5 3 4 10 8 6 11
- σ\_3 = 11 3 5 10 2 4 1 0 8 9 7 6
- σ\_4 = 6 1 4 8 3 0 2 5 9 10 11 7
- σ\_5 = σ\_2

σ\_2, σ\_3 and σ\_4 are pairwise distinct, so from σ\_2 on the sweeps repeat with period exactly 3. σ\_1 is a LexBFS ordering, so this is a sequence of the kind the paper considers.

Checks for the 12-vertex example:

- An exhaustive search over all connected split graphs on up to 7 vertices and all starting orderings ([scripts-split/s.c](scripts-split/s.c)) finds only 2-cycles. The longest pre-period is 4.
- Random sampling ([scripts-split/split2.py](scripts-split/split2.py) and `s.c`) shows that the longest pre-period grows with the sizes of the clique and of the independent set (up to 8 at 8 + 8 vertices).
- A hill-climbing search ([scripts-split/hc.c](scripts-split/hc.c)) that tries to make the pre-period long found a 14-vertex split graph with an eventual 6-cycle (clique 0 to 6; [scripts-split/ver14.py](scripts-split/ver14.py) rechecks it). Removing vertices and edges while a cycle longer than 2 survives ([scripts-split/mn.c](scripts-split/mn.c)) left the 12-vertex graph above, with a 3-cycle. In random tests (300,000 starting orderings for each candidate), removing any single vertex or edge loses the long cycle.
- [scripts-split/ver2.py](scripts-split/ver2.py) recomputes the sweeps with a separate implementation.
- The graph is not a cocomparability graph: it has the asteroidal triple 6, 7, 10, and [scripts-split/cocomp.py](scripts-split/cocomp.py) finds no cocomparability ordering. So it says nothing about the cocomparability conjecture. Like every split graph, it is chordal. LexCycle = 2 was already known to fail for chordal graphs: the paper's own G\_3 (Figure 2, LexCycle ≥ 3) and G\_4 (Figure 3, LexCycle ≥ 4) are chordal. So what is new is only the split case.
- The paper's own 3-cycle example G\_3 (Figure 2) is not a split graph. No split graph on its nine vertices realises the three orderings printed there, as we transcribed them (exhaustive check over all clique/independent splits, [scripts-split/g3.c](scripts-split/g3.c)). The paper's Starjoin graphs are not split either, because the vertices g\_i are pairwise non-adjacent and each has neighbours outside the clique.

### Lean (Part 1)

[`LexBFSSplitFamily.lean`](lean/LexBFSSplitFamily.lean) (one file, 2,259 lines) checks the theorem in full. Checking it takes about 35 minutes and up to 14 GB of memory, almost all of it in the kernel checks of the base cases.
- `SplitFam.split_family`: for every k ≥ 16, the graph `E k` on {0,…,3k−1} has 0,…,k−1 pairwise adjacent and k,…,3k−1 pairwise non-adjacent (`family_clique`, `family_indep`), it is connected (`family_connected`), `T 0 k` is an ordering of all 3k vertices, and for every j, `(lexPlus (E k) (3k))^[j] (T 0 k) = T 0 k` holds if and only if 4k divides j.
- `lexPlus` is LexBFS⁺ written as an executable algorithm, character for character the same code as in our other LexCycle files.
- The proof follows the four steps above (`tmpl_del`, `A_del`, `beat_transfer`, `crit_step`, `valid_step`, `rot`, `period_exact`). The base case k = 69 and each k from 16 to 68 are checked by kernel computation (`decide +kernel` on a Boolean form of the criterion, `critB`, proved sound in `critL_of_critB`).
- It uses only the standard axioms (propext, Classical.choice, Quot.sound). No `sorry`, no `native_decide`, no `bv_decide`.

[`LexBFSSplit3.lean`](lean/LexBFSSplit3.lean) (112 lines) checks the 12-vertex example:
- `CocompLex.split_clique` and `CocompLex.split_indep`: 0 to 5 are pairwise adjacent and 6 to 11 pairwise non-adjacent.
- `CocompLex.split_connected`: the graph is connected.
- `CocompLex.split_iterates`, `CocompLex.split_period3` (σ\_{j+5} = σ\_{j+2} for every j) and `CocompLex.split_distinct`.

All are proved by `decide`, with no axioms except the standard ones in `split_connected`.

### Earlier claims searched (Part 1)

We searched GitHub issues, code and READMEs for LexCycle and LexBFS with split, OpenAlex (a title and full-text search for LexBFS split graph cycle, and the citers of the paper), DataCite records from 2026, and the index of Zenodo titles. We found nothing. Not read: the theses of L. Mouatadid (Toronto, 2018) and J. Dusart (Paris), and P. Charbit's habilitation.


# Part 2: trees

## The question and its history

P. Charbit, M. Habib, L. Mouatadid and R. Naserasr, "A new graph parameter to measure linearity" (arXiv 1702.02133; J. Graph Theory, 2023) study the sequence σ\_{i+1} = LexBFS⁺(σ\_i) and its eventual cycle length, LexCycle. Conjecture 1.2 there says that LexCycle = 2 for cocomparability graphs. Trees have a history of their own across the versions of the paper.

- **arXiv v1 (2017), Section 3.5, Theorem 8:** "Let T (V, E) be a tree and {σ\_i}\_{i≥1} be a sequence of consecutive BFS+ ordering of T , then σ4 = σ2." Here σ\_1 is any BFS ordering. The proof uses Jordan's 1869 lemma that two BFS sweeps on a tree end at the two ends of a diametral path.
- **arXiv v2 and v3 (the COCOA 2017 version):** v2 says that "trees have small LexCycle" and points to the arXiv version. v3 says that "proper interval, interval, cobipartite, domino-free cocomparability graphs, and trees all have LexCycle = 2". Both keep the same Theorem 9 (σ\_4 = σ\_2).
- **arXiv v4 (2021), Theorem 5.17:** "Let T = (V, E) be a tree, there exists an ordering σ0 such that the sequence of consecutive BFS+ {σi}i≥1 starting with σ0 satisfies: σ4 = σ2."
- **arXiv v5 (2022) and the journal version, Conclusion & Perspectives:** "Outside cocomparability graphs, we wonder if the conjecture holds for split graphs as well. And, although we haven't been able to prove the conjecture for trees, we strongly believe that it holds for trees using BFS only – the lack of cycles on trees implies that every LexBFS is a BFS ordering."
- J. Xu and Y. Gao, "The LexCycle on P2 ∪ P3-free cocomparability graphs" (DMTCS 22:4, 2020, arXiv 1904.08076) cite the tree case as shown in the 2017 version.

So the authors withdrew the tree case themselves. Below is a complete proof from every starting ordering, with the sharp index (σ\_5 = σ\_3), and a small tree on which σ\_4 ≠ σ\_2. The approach is theirs: on a tree LexBFS⁺ is a BFS, and the roots of the sweeps settle on a diametral path by Jordan's lemma. The proof turned out to be short.

## Theorem

Let T be a tree. Take any ordering σ\_0 of V(T) (it does not have to be a LexBFS ordering), and let σ\_{i+1} = LexBFS⁺(T, σ\_i). Then σ\_5 = σ\_3. Hence σ\_{i+2} = σ\_i for every i ≥ 3, and LexCycle(T) = 2 when T has at least 2 vertices (σ\_{i+1} starts with the last vertex of σ\_i, so σ\_{i+1} ≠ σ\_i). This is more than the authors asked for: they asked only for an eventual 2-cycle.

Step 1 below also answers "for trees using BFS only": on a tree, every LexBFS⁺ sweep is a BFS whose ties are broken by the previous ordering, so the theorem is a statement about BFS⁺ sweeps.

**The index 3 cannot be lowered.** On the tree with edges 01, 12, 03, 05, 34 (the path 2-1-0-3-4 with a leaf 5 at 0), start from σ\_0 = 012345. Then σ\_1 = 503142, σ\_2 = 210354, σ\_3 = 430512, σ\_4 = 210534 and σ\_5 = 430512, so σ\_4 ≠ σ\_2.

Here σ\_1 is a BFS ordering, so σ\_1, σ\_2, σ\_3, σ\_4 is a sequence of consecutive BFS⁺ orderings with σ\_4 ≠ σ\_2. This is a counterexample to Theorem 8 of v1 (Theorem 9 of v2 and v3) as stated, with their indexing (σ\_1 a BFS ordering, σ\_{i+1} = BFS⁺(σ\_i)) and with BFS⁺ read as LexBFS⁺, which the paper treats as the same thing on trees. In σ\_2 the children 3 and 5 of vertex 0 are ordered by σ\_1; in σ\_4 they are ordered by σ\_3, and the two orders differ. The existence form in v4 does follow from our theorem: start from σ\_1 of any sequence.

## Proof

LexBFS⁺(π) starts at the last vertex of π. Among tied vertices it takes the one that comes last in π.

**Step 1: on a tree, LexBFS⁺ is BFS.** When a vertex w is still unvisited, its label holds only the stamp of its first visited neighbour, its parent p(w). The other neighbours of w lie in subtrees that can be reached only through w. So labels compare like the visit times of the parents, which is BFS. Vertices with the same parent have equal labels. Among them, the one that comes last in π goes first.

So LexBFS⁺(π) is the BFS ordering from the root r = last(π) in which the children of each vertex appear in decreasing order of their position in π. A BFS ordering is determined by its root and the order of the children of each vertex. Call the root ρ(τ) = first(τ).

**Step 2: the last vertex.** Let τ be a BFS ordering with root ρ, let L be the largest depth, and let h(x) be the height of the subtree at x. The vertices at depth L appear in τ in lexicographic order of their sequences of child ranks. So last(τ) is found by starting at ρ and, at each vertex, moving to the latest child c (in τ's child order) with h(c) = h(current) − 1.

**Step 3: how the child order changes.** Let τ be a BFS ordering with root ρ, let τ' = LexBFS⁺(τ), and let ρ' = last(τ). Let P be the path from ρ' to ρ.
- (a) If v is not on P, then the neighbour of v towards ρ' is also its neighbour towards ρ. So v has the same children for both roots, and τ' lists them in the reverse of their order in τ.
- (b) If v is on P and v ≠ ρ, let q be the neighbour of v towards ρ. In τ, q comes before v and every other neighbour of v comes after v. So in τ', q is the last child of v. The other children of v for root ρ', which are off P, come in the reverse of their order in τ. For v = ρ, all children for root ρ' are off P, and part (a)'s rule (reversal) applies.

**Step 4: the roots.** Write ρ\_i = first(σ\_i), so ρ\_{i+1} = last(σ\_i).
- ρ\_{i+1} is a vertex farthest from ρ\_i, because BFS lists vertices by distance from the root.
- Classical: in a tree, a vertex farthest from any vertex has eccentricity equal to the diameter D. So ecc(ρ\_2) = D.
- ρ\_3 is at distance D from ρ\_2, so ecc(ρ\_3) = D.
- Let P be the path from ρ\_3 to ρ\_2. It has length D.

Claim: ρ\_4 = ρ\_2 and ρ\_5 = ρ\_3.
- σ\_3 has root ρ\_3, and its largest depth is ecc(ρ\_3) = D. Follow Step 2 in σ\_3. At a vertex v of P at depth t, the neighbour c of v towards ρ\_2 has h(c) = D − t − 1, the largest possible height. By Step 3(b), applied to the sweep σ\_2 → σ\_3 (from root ρ\_2 to root ρ\_3), c is the last child of v. So the descent follows P all the way to ρ\_2, and ρ\_4 = ρ\_2.
- In the same way, σ\_4 has root ρ\_2 with largest depth D. Step 3(b) for σ\_3 → σ\_4 makes the neighbour towards ρ\_3 the last child along P. So ρ\_5 = ρ\_3.

**Step 5: σ\_5 = σ\_3.** Both have root ρ\_3. The sweeps σ\_3 → σ\_4 and σ\_4 → σ\_5 both run between ρ\_3 and ρ\_2, so their path is P. Compare the child orders vertex by vertex.
- v off P: by 3(a), the order is reversed twice, so it is the same in σ\_5 as in σ\_3. The child sets are the same as well.
- v on P: the children for root ρ\_3 are the neighbours of v off P, plus the neighbour c towards ρ\_2 (if v ≠ ρ\_2).
  - The off-P neighbours are reversed twice, by 3(a) at v = ρ\_2 and by 3(b) elsewhere, so their relative order is unchanged.
  - c is the last child in σ\_5, by 3(b) for σ\_4 → σ\_5, whose old root is ρ\_4 = ρ\_2. It is also the last child in σ\_3, by 3(b) for σ\_2 → σ\_3, whose old root is ρ\_2.

So σ\_5 and σ\_3 have the same root and the same child orders, hence σ\_5 = σ\_3. ∎

Steps 4 and 5 use only that ρ\_2 is a diameter endpoint. The step σ\_2 → σ\_4 can fail because σ\_2 came from σ\_1, whose root ρ\_1 may be off the line through ρ\_2 and ρ\_3.

## Lean

[`LexBFSTrees.lean`](lean/LexBFSTrees.lean) (one file, 1,363 lines) checks the theorem in full.
- `CocompLex.tree_lexBFSplus`: for every edge list E on {0,…,n−1} whose graph is a tree (Mathlib's `SimpleGraph.IsTree`) and every ordering σ of {0,…,n−1}, `(lexPlus E n)^[5] σ = (lexPlus E n)^[3] σ`. Here `lexPlus` is LexBFS⁺ written as an executable algorithm.
- `CocompLex.sharp_tree_counterexample`: the 6-vertex graph above is a tree, and σ\_4 ≠ σ\_2 from σ\_0 = 012345. `CocompLex.sharp_iterates` lists σ\_1 to σ\_5.
- Both use only the standard axioms (propext, Classical.choice, Quot.sound). No `sorry`, no `native_decide`.

The Lean proof follows a slightly different route from the hand proof: it shows that σ\_3 satisfies the defining criterion of LexBFS⁺(σ\_4) and then uses that this criterion determines the output. The facts it uses are the ones above: parents come before children, sibling order follows the previous sweep, depth from the root never decreases, the double-sweep lemma, and the last-vertex step. The equality LexCycle = 2 (rather than at most 2) is the one-line remark in the theorem and is not in Lean.

## Credits and what was not read (Part 2)

- Approach and question: Charbit, Habib, Mouatadid and Naserasr (all versions of arXiv 1702.02133). The root step is Jordan's 1869 lemma on diametral paths, as in their v1.
- Not read: the theses of L. Mouatadid (Toronto, 2018) and J. Dusart (Paris), P. Charbit's habilitation, and the typeset journal text (we read arXiv v1 to v5).

## Computer checks for Part 2 ([scripts-trees/](scripts-trees))
- [`exh.py`](scripts-trees/exh.py): every tree on 2 to 8 vertices and every starting ordering. σ\_5 = σ\_3 and σ\_6 = σ\_4 always, and σ\_4 ≠ σ\_2 occurs from 6 vertices on.
- [`pre2.py`](scripts-trees/pre2.py): 20,000 random trees on up to 40 vertices, preperiod at most 3.
- [`forest.py`](scripts-trees/forest.py): random forests, also preperiod at most 3 and cycle 2. Forests are not covered by the proof above.

