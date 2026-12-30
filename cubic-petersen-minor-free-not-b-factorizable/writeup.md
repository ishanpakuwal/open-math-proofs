# A cubic graph without a Petersen minor that is not B-factorizable

**AI-assisted proof (Claude)**

## The question

K. Kashiwabara, *Scheduling partial round robin tournaments subject to home away pattern sets*, Electron. J. Combin. 16 (2009) R55 (arXiv 0809.3682), Section 5:

> "The cubic bipartite graph shown in Example 24 has a Petersen minor. We do not know whether there exists a cubic graph without a Petersen minor that is not B-factorizable."

Definitions (paper, Sections 2.1-2.3). Teams V, |V| even; K = pairs of teams, C = equal partitions {H, A} of V. PM(V) is the set of vectors (χ\_q, e\_c) in N^{K∪C} with q a perfect matching of K\_V in which every pair has one team in H and one in A. N(PM) = nonnegative integer combinations; N̄(PM) = {v : kv ∈ N(PM) for some k ≥ 1}. A regular graph (V, E) is **B-factorizable** if every v ∈ N̄(PM) with v|\_K = χ\_E lies in N(PM). For a cubic graph this says: whenever a 3-day home-away table admits a *fractional* schedule of the edges of G, it admits a real one, i.e. a 3-edge-colouring in which colour d joins H(d) to A(d).

## Result

**Theorem.** Let G be the cubic graph on V = {0,…,9} with edges
04, 06, 07, 15, 17, 18, 25, 28, 29, 37, 38, 39, 46, 49, 56.
G is planar and 3-connected, has no Petersen minor, and is not B-factorizable. So the answer to Kashiwabara's question is yes.

Witness: the home sets H(1) = {0,5,7,8,9}, H(2) = {0,2,3,6,8}, H(3) = {0,1,2,4,8} (A(d) the complements), v = χ\_E + e\_{c1} + e\_{c2} + e\_{c3}.

**Computed (not needed for the theorem).** Exhaustive LP check of every 3-day table: all connected cubic graphs on 4, 6 and 8 vertices are B-factorizable, so 10 vertices is the smallest order. Of the 19 connected cubic graphs on 10 vertices, exactly 4 have a table with a double cover but no compatible colouring, and G is the only planar one. The pentagonal prism passes, as the paper says. Kashiwabara's Conjecture 17 (k-gonal prisms are B-factorizable): an exact search over all fractional schedules finds no counterexample for k = 5 and 6; for k = 7 to 11 only schedules in multiples of 1/60 were searched, again with no counterexample; and no double-cover counterexample exists for prisms up to 20 vertices. Conjecture 27 (fractional ⇒ double cover): no counterexample on any cubic graph with 8 vertices; exact on all 19 connected cubic graphs with 10 vertices; none found on the 12-vertex cubic graphs (schedules in multiples of 1/6 and 1/60) or the 14-vertex ones (multiples of 1/6). These are computations only, not proofs.

## Proof

**Planar, no Petersen minor.** Faces of a plane embedding: 046, 1378, 1258, 2389, 01567, 24569, 03479 (7 faces, 10 − 15 + 7 = 2). A Petersen minor of G would need 10 disjoint nonempty branch sets in 10 vertices, so all are singletons; then the 15 Petersen edges map injectively into the 15 edges of G, so G would be the Petersen graph. But G has the triangle 0-4-6 and the Petersen graph has girth 5. (Planarity alone also excludes the minor; the Lean proof uses the counting argument.)

**v ∈ N̄(PM): a double cover.** 2v is the sum of these six compatible perfect matchings (two per day), which cover every edge exactly twice:
- day 1: {04,17,28,39,56}, {06,15,28,37,49}
- day 2: {04,18,29,37,56}, {07,18,25,39,46}
- day 3: {06,17,25,38,49}, {07,15,29,38,46}

**v ∉ N(PM): no compatible 3-edge-colouring.** Any representation of v uses three generators, one per day, whose matchings partition E; that is a 3-edge-colouring with colour d crossing (H(d), A(d)). The pairs that do not cross are: day 1: 07, 46; day 2: 06, 15, 17, 28, 38, 49; day 3: 04, 18, 28, 37, 39, 56.
Edge 28 must get colour 1. At vertex 8, 18 and 38 get colours 2 and 3; 18 cannot be 3, so 18 = 2 and 38 = 3. At vertex 3, {37, 39} = {1, 2}.
- If 37 = 1, then 39 = 2. At 7: 07 ∈ {2,3} and 17 ∈ {1,3}, so 17 = 3 and 07 = 2. At 0: 04 ∈ {1,2}, 06 ∈ {1,3}, so 04 = 1 and 06 = 3. At 9: 39 = 2, so 29 = 3 (29 ∈ {2,3} at vertex 2) and 49 = 1, clashing with 04 = 1 at vertex 4.
- If 37 = 2, then 39 = 1. At 7: 07 = 3 and 17 = 1. At 1: 15 = 3. At 5: 25 = 2, so 29 = 3 and 56 = 1. At 9: 49 = 2, but 49 does not cross on day 2. ∎

## Lean

[`lean/BFact.lean`](lean/BFact.lean) (353 lines, sha256 db22543777a2d3e08a1be59d553b63b572671296e78a168cd02b1e783fc6c433), Lean 4.36.0 with Mathlib v4.36.0, axioms propext, Classical.choice, Quot.sound only, no sorry and no native\_decide. Headline `BFact.answer : G.IsRegularOfDegree 3 ∧ ¬ IsMinor Petersen ∧ ¬ BFactorizable G`.
- `PM`, `N` (AddSubmonoid.closure), `Nbar` and `BFactorizable` follow Definition 4. An equal partition {H, A} is stored as the half containing team 0 (a bijective encoding).
- `IsMinor` is the usual branch-set definition (disjoint, nonempty, induced-connected branch sets, with an edge between the branch sets of adjacent vertices). The Petersen graph is the Kneser graph K(5,2).
- Non-membership: a multiset of generators summing to v has exactly 3 elements, by counting the partition coordinates. They give three compatible perfect matchings, and `omega` refutes the resulting 0/1 system.
- Planarity is not in Lean, since Mathlib has no planarity; the minor exclusion does not need it.

## Companion work

Conjecture 21 of the same paper (every K\_{k,k} is B-factorizable) was refuted for every k ≥ 5 in our result [number 193](../README.md#193-kashiwabaras-conjecture-fails-for-every-complete-bipartite-league-k_kk-with-k--5) of this repository.

## Earlier claims

Searched on 30 December 2026: OpenAlex citers of the EJC version (5) and the arXiv version (0); GitHub issues, code and READMEs (arXiv id, "B-factorizable", author, topic words); indexes and collections of AI-written preprints and results; DataCite, Zenodo included ("home-away pattern", Kashiwabara, "HAP set", "B-factorizable"). Nothing addresses this question. One related record: P. Garcia-Milà, *A 26-team counterexample for home-away pattern sets* (Zenodo 25568262, 23 Dec 2026). Its abstract refutes Briskorn's conjecture, i.e. B-factorizability of K\_26 (the paper's Conjecture 5). We read its abstract; its PDF could not be read here, so the full text was not checked for the cubic question. The abstract treats only the complete round robin on 26 teams.

## Scripts

[`scripts/lpcheck.py`](scripts/lpcheck.py) (exhaustive LP over all 3-day tables), `scripts/hap2.py` (SAT search for double-cover counterexamples), `scripts/verify.py` (independent check of the witness), `scripts/c27.py` (Conjecture 27 test). Requires networkx, scipy, python-sat, nauty-geng.
