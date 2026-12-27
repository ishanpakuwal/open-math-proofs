# Wheels do not minimize the number of K₄-subdivisions

**AI-assisted proof (Claude)**

## The question

T. Miltzow, J. M. Schmidt and M. Xia, *Counting K₄-subdivisions*, Discrete Mathematics 338 (2015); arXiv:1411.4819.

Let φ(n) be the minimum number of distinct K₄-subdivisions (as subgraphs) contained in a 3-connected graph on n vertices. The authors prove (1/32)n³ − (1/16)n² ≤ φ(n) ≤ C(n−1, 3). The upper bound comes from the wheel on n vertices: every K₄-subdivision of a wheel has the hub as a branch vertex and is fixed by its three rim branch vertices.

**Conjecture 7.** For every n, φ(n) = C(n−1, 3).

## Result

The conjecture is false. The smallest counterexample is the triangular prism (n = 6). It has exactly 6 K₄-subdivisions, while the wheel W₆ has C(5, 3) = 10.

There are counterexamples for every n from 6 to 10:

| n | φ(n) | C(n−1, 3) | a graph attaining the value (graph6) |
|---|---|---|---|
| 4 | 1 | 1 | K₄ |
| 5 | 4 | 4 | W₅ |
| 6 | **6** | 10 | triangular prism, `EUxo` |
| 7 | **17** | 20 | `FEhvO` (degrees 3,3,3,3,3,3,4) |
| 8 | **23** | 35 | cubic, `GCZJd_` |
| 9 | **54** | 56 | `H?otQjo` |
| 10 | **≤ 70** | 84 | cubic, `ICOef?kF?` |

The values for n ≤ 9 are exact. For n = 10, only cubic graphs were searched, so 70 is an upper bound.

## Proof for the prism

Let the prism have triangles a₁b₁c₁ and a₂b₂c₂, and rungs a₁a₂, b₁b₂, c₁c₂. It is 3-connected, with 6 vertices and 9 edges.

A K₄-subdivision with s subdivision vertices has 4 + s vertices and 6 + s edges.
- With 4 vertices it would be a K₄ in the prism. The prism has none.
- With 5 vertices it needs 7 edges on 5 vertices. Deleting any vertex of the prism leaves only 6 edges.
- So every K₄-subdivision uses all 6 vertices and 8 of the 9 edges: it is the prism minus one edge e.

Deleting a rung, say a₁a₂, leaves a₁ and a₂ with degree 2. Smoothing a₁ turns b₁ and c₁ into a double edge, so the result is not a subdivision of K₄. Deleting a triangle edge, say b₁c₁, leaves b₁ and c₁ with degree 2. Smoothing them gives edges a₁b₂ and a₁c₂, and together with a₁a₂, a₂b₂, a₂c₂, b₂c₂ this is a K₄.

So the prism has exactly 6 K₄-subdivisions, one for each triangle edge, and 6 < 10 = C(5, 3). ∎

## How the table was computed

Deleting edges cannot create new K₄-subdivisions, and every 3-connected graph contains a spanning minimally 3-connected subgraph. So φ(n) is a minimum over minimally 3-connected graphs only.

- `gen.py` lists them, from nauty `geng`, keeping a graph when it is 3-connected and every edge deletion breaks 3-connectivity. For n = 9 it uses `geng -C -d3 9 14:21`, since a minimally 3-connected graph has at most 3n − 6 edges.
- `cnt.c` counts K₄-subdivisions. It enumerates edge subsets with all degrees at most 3, then checks that there are exactly 4 vertices of degree 3, no leftover cycles, and exactly one branch path between each pair of branch vertices.
- `brute.py` is an independent NetworkX count, by smoothing degree-2 vertices and testing isomorphism with K₄. It agrees on all three graphs with n = 6, on the minimizers for n = 7 and 8, and on the n = 10 graph.

Numbers of minimally 3-connected graphs searched: 1, 1, 3, 5, 18 and 57 for n = 4 to 9.

    for n in 6 7 8; do geng -q -d3 $n | python3 gen.py | cut -d'#' -f1 | ./cnt | sort -n | head -1; done

## Lean check

`K4Subdivisions.lean` (Lean 4.36.0, Mathlib v4.36.0, about 400 lines) proves that Conjecture 7 is false, with nothing assumed. There is no `sorry` and no `native_decide`, and `#print axioms K4Sub.conjecture7_false` lists only `propext`, `Classical.choice` and `Quot.sound`.

* `IsK4Subdivision G H`, for a Mathlib `SimpleGraph` G and a subgraph H, is the general definition. It asks for four distinct branch vertices and six paths, one for each pair, with internally disjoint paths: an inner vertex of one path is not a branch vertex and lies on no other path. H must be exactly the union of the six paths.
* `IsThreeConnected G`: G has more than 3 vertices and stays connected after deleting any set of at most 2 vertices.
* `phi n` is the least value of `{H | IsK4Subdivision G H}.ncard` over 3-connected graphs G on `Fin n`.
* `conjecture7_false : ¬ ∀ n, 4 ≤ n → phi n = (n - 1).choose 3`.

How it is proved:

* `prism_three_connected`: for each set S of at most 2 vertices, a reachability closure inside the rest is computed by `decide +kernel`, and proved sound.
* `prism_count`: the prism has at most 6 K₄-subdivisions. The general lemmas say three things about any K₄-subdivision. Branch vertices have degree 3, inner vertices degree 2 and all other vertices degree 0 (`ncard_cases`). No inner vertex has two adjacent branch vertices as its neighbours (`no_triangle`). A K₄-subdivision is determined by its edge set (`T_injOn`). Kernel computation then shows that exactly 6 of the 512 edge subsets of the prism pass these tests (`Q_count`).
* Hence φ(6) ≤ 6 < 10 = C(5, 3).

Lean proves the upper bound only; the exact count 6 and the table for n = 7 to 10 are not in Lean. These are computer checks outside the proof.

## Remarks

- The gap shrinks at n = 9 (54 against 56). The data do not settle whether wheels are optimal for all large n. Prisms are not: the prism on 2k vertices has 6, 32, 110, 312, 798 and 1920 K₄-subdivisions for k = 3 to 8.
- A search for a family that beats the wheel at every size found none. Over all Halin graphs with 8 to 14 vertices (`halin.py`; leaf cycle in depth-first order), the minimum is 23, 56, 70 for n = 8, 9, 10, and from n = 11 to 14 it equals the wheel's C(n−1, 3), attained by the wheel itself. Random minimally 3-connected graphs improved by local search (`hc.py`) gave nothing below 145 for n = 11 (wheel 120) or below 185 for n = 12 (wheel 165). Every graph that beats the wheel has at most 10 vertices, and all of them are cubic or almost cubic. So the wheel may well be optimal for n ≥ 11.
- The paper's bound φ(n) = Θ(n³) is unaffected.

## Earlier claims

A search of the web, GitHub code and repositories, the 10m-u open-problems catalog and the kolinhuang0427 results list found no earlier counterexample. The published Discrete Mathematics version still states Conjecture 7.
