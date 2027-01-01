# Distance preservation games on a path: "at least" distances can rule out jump stability

**AI-assisted proof (Claude)**

## The question

Deligkas, Eiben, Goldsmith, Knop and Schierreich, *Stability in Distance Preservation Games on Graphs* (arXiv 2602.15784, v2 February 2026; doi 10.65109/igtg2329), place agents on distinct vertices of a graph. Agent a has a set M_a of agents it cares about and an ideal distance d_a(b) for each b in M_a. Its cost is the sum over b in M_a of |d_a(b) − dist(π(a), π(b))|. An allocation is *jump stable* if no agent can lower its cost by moving to an empty vertex.

Their conclusion defines "at least" distances: an agent who wants to be at least d away from b pays 0 when the distance is at least d, and d − dist otherwise. It then says: "One less obvious direction that we would like to highlight is the existence of jump and swap stable allocations on paths under 'at least' and 'at most' distance functions. Despite our efforts to resolve the question, in both directions, the problem remained hard to crack."

## Result

**Theorem.** Take the path on 5 vertices 0, 1, 2, 3, 4 and three agents A, B, C. A wants to be at least 3 away from B, B at least 3 away from C, and C at least 3 away from A (nobody cares about anyone else). No allocation is jump stable.

So for "at least" distance functions, jump-stable allocations need not exist on paths.

## Proof

Reversing the path and relabelling the agents cyclically (A to B to C to A) both preserve the instance. So the 60 allocations fall into 10 classes. In the table, a dot is an empty vertex, the costs are listed as (A, B, C), and the last column is a profitable jump.

| allocation | costs | profitable jump |
|---|---|---|
| A B C . . | 2, 2, 1 | A to vertex 3: cost 2 to 1 |
| A B . C . | 2, 1, 0 | A to vertex 4: cost 2 to 0 |
| A B . . C | 2, 0, 0 | A to vertex 3: cost 2 to 1 |
| A C B . . | 1, 2, 2 | B to vertex 3: cost 2 to 1 |
| A . B C . | 1, 2, 0 | B to vertex 1: cost 2 to 1 |
| A . B . C | 1, 1, 0 | B to vertex 1: cost 1 to 0 |
| A C . B . | 0, 1, 2 | B to vertex 4: cost 1 to 0 |
| A . C B . | 0, 2, 1 | B to vertex 4: cost 2 to 1 |
| A . . B C | 0, 2, 0 | B to vertex 1: cost 2 to 0 |
| . A B C . | 2, 2, 1 | A to vertex 0: cost 2 to 1 |

Every allocation has a profitable jump. ∎

The reason, in short: the three pairs can't all be 3 apart on 5 vertices, and whoever is short of its target can always find an empty vertex farther from that target.

## Lean

`lean/DPG.lean` (77 lines, axioms `propext`, `Classical.choice`, `Quot.sound`) proves `DPG.no_jump_stable`: for every injective allocation π of the 3 agents on `pathGraph 5`, some agent a and some empty vertex v satisfy cost(after the jump) < cost(before). Costs are measured with Mathlib's graph distance `(pathGraph 5).dist`. The file proves in general that this distance is the difference of the labels (`DPG.pathGraph_dist`, for every n). The 60 allocations are then checked by `decide +kernel`.

## Computations

- The same cyclic instance, with "at least d" on the path with n vertices, has no jump-stable allocation exactly when 2d > n, for all n ≤ 12 and 2 ≤ d ≤ n − 1 (`scripts/cyc.py`). So every path with 5 to 12 vertices has such an instance (larger paths not checked).
- With 2 agents there is always a jump-stable allocation on paths up to 6 vertices. With 3 agents the 5-vertex path is the smallest failure (`scripts/dpg.c`, all distance profiles up to 4).
- The other three cases of their question stay open: jump stability with "at most" distances, and swap stability with either kind. No failure was found with up to 3 agents (distances up to 4, paths up to 6 vertices) or 4 agents (distances up to 2, paths up to 7 vertices).

## Earlier claims searched

OpenAlex title search and citers of both the graphical paper and Aziz, Chan, Lederer, Narang and Walsh's *Distance Preservation Games* (IJCAI 2025, arXiv 2505.05765, the interval model; its conclusion doesn't raise this question). Also GitHub code, issue and README searches for the arXiv id and "distance preservation", the collections (kolinhuang0427, 12fn, alvinhhh, MathNotSlop, Toolbloxindex, DannyExperiments, sparklesviii23, 6/clank-lab, LuminaBench, 10m-u/open-problems-catalog), He's index and DataCite. Nothing found on this question.
