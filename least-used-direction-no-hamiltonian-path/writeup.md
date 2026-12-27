# The least-used-direction rule never gives a Hamiltonian path on an AUSO of dimension 7 or more

**AI-assisted proof (Claude)**

## The question

Y. Aoshima, D. Avis, T. Deering, Y. Matsumoto and S. Moriyama, *On the existence of Hamiltonian paths for history based pivot rules on acyclic unique sink orientations of hypercubes*, Discrete Applied Mathematics 160 (2012), arXiv:1110.3014.

A history-based pivot rule walks along improving edges of an acyclic unique sink orientation (AUSO) of the d-cube and picks the next direction using the past of the walk. The authors counted the Hamiltonian paths that such rules can follow (Table 1: for the least-used-direction rule, 1, 1, 1, 2, 0, 0 paths in dimensions 2 to 7). They conjectured that, except for Zadeh's least-entered rule, no such Hamiltonian path exists in any dimension greater than 6. They proved this for the other rules and left the **least-used-direction (LUD)** rule open: "We present proofs of these conjectures in the next section for all rules except for the least-used direction rule." Deering's McGill thesis (July 2010), *The least-used direction pivot rule on acyclic unique sink orientations*, studies the rule further. It reports that there are no such paths in dimensions 6, 7 and 8 and proves nothing for larger dimensions.

LUD rule: at each step take an improving direction whose (unsigned) direction has been used least often so far; ties are broken in any way.

## Result

**Theorem.** For every d ≥ 7, no Hamiltonian path on an acyclic unique sink orientation of the d-cube follows the least-used-direction rule, whatever the tie-breaking.

This proves the LUD case of the conjecture (dimensions greater than 6).

## How the proof goes

Write n = d − 1 and translate and relabel the cube so that the path starts at ∅ and the first d steps use the directions 0, 1, …, n in order. (These first d steps must use d different directions: at that stage every unused direction leads to an unvisited vertex, which along a Hamiltonian path of an acyclic orientation is always an improving direction, and it has count 0.)

Two facts drive everything:

1. Along a Hamiltonian path that follows an acyclic orientation, every edge points from the earlier vertex to the later one. So the improving directions at time t are exactly the directions leading to unvisited vertices.
2. In a unique sink orientation every face also has exactly one source (reverse all edges in the face's directions; reversing one direction class keeps the USO property). So if p_s is a source of the smallest face containing p_s and p_t (all its face neighbours are visited after s), then p_t (t > s) is not: some face neighbour of p_t was visited before t.

With these, the walk is forced. For each step, the LUD rule allows only directions of least count, and every allowed direction except one or two is ruled out by fact 2 with one of four earlier vertices as the source: ∅, an initial vertex {0, …, x}, the vertex {n} (time 2n+1), or the vertex {1, …, n} (time 3n+2). The forced walk is (sets of coordinates):

- up: ∅, {0}, {0,1}, …, {0,…,n};
- down: remove n−1, n−2, …, 0, reaching {n} at time 2n+1;
- then {1,n}, {1}, {1,2};
- branch I: {1,2,3}, …, {1,…,n−1}, where it is stuck (the only remaining candidate, adding n, is ruled out by {n});
- branch II: {1,2,n}, {1,2,3,n}, …, {1,…,n}, then {1,…,n−3, n−1, n}, then add 0; then
  - II.a (remove n−3), then either remove 0 and then n−4, …, 1 (stuck at {n−1, n}), or remove n−4, …, 1 (stuck at {0, n−1, n});
  - II.b (remove n), then remove n−3, …, 1 (stuck at {0, n−1}).

Every branch ends with no allowed direction, so no Hamiltonian LUD path exists. The step counts stay below 4n+4 < 2^(n+1), so the path never runs out of vertices before the contradiction. The argument needs n ≥ 6 in a few places (for example n − 4 ≥ 2), which is why it covers d ≥ 7.

A small C program (`lud_search.c`) that searches all LUD Hamiltonian paths with only the "no two sources in a face" pruning reproduces the paper's counts 1, 1, 1, 2 for d = 2 to 5 and finds none for d = 6 to 10; its search tree for d ≥ 7 is exactly the tree above.

## Lean

`lean/LeastUsedDirection.lean` (Lean 4.36, Mathlib; about 1,550 lines, about 5 minutes to compile) proves the whole theorem with nothing assumed:

- `LUD.lud_conjecture (hd : 7 ≤ d) (out) (ho : IsOrientation out) (hu : IsUSO out) (ha : IsAcyclic out) (p dir) : ¬ IsLUDHamPath out p dir`
- Definitions (standard): vertices are `Finset (Fin d)`; `IsOrientation` (each edge has exactly one direction); `IsUSO` (every face has exactly one sink); `IsAcyclic` (no directed cycle, via `Relation.TransGen`); `IsLUDHamPath` (injective on the 2^d time steps, each step along an outgoing edge, and the direction taken has least use count among all outgoing directions).
- Main parts: `uso_unique_source` (unique source per face, from the one-direction reversal lemma `revSet_single`), `initial` (first d steps), `core_of_path` (normalisation), `core_false` (the case tree: `trunk`, `branchI`, `stageII`, `stage34`, `branchIIb`, `stageIIa`, `branchL2`, `branchL3`).
- `#print axioms LUD.lud_conjecture`: propext, Classical.choice, Quot.sound.

## Earlier claims

No earlier proof found (27 December 2026). We searched GitHub (repositories, code and issues), large collections of AI-written results, DataCite (Zenodo, theses and arXiv, including the later papers of Avis, Moriyama and Deering) and the web. The published version of the paper still leaves this rule open. Deering's thesis only reports the absence of such paths in dimensions 6 to 8. Among the few papers that cite the source, Thomas's exponential lower bounds for history-based rules ([arXiv:1706.09380](https://arxiv.org/abs/1706.09380)) and Avis and Friedmann's paper on Cunningham's rule ([arXiv:1305.3944](https://arxiv.org/abs/1305.3944)) do not settle it. The case d = 6 is covered by the paper's own computation, not by this proof.
