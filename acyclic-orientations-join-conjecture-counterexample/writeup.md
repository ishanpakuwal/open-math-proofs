# A counterexample to the join conjecture for acyclic orientations

**AI-assisted proof (Claude)**

**Lean status:** Complete for the counterexample (the four counts 24, 24, 240 and 216). The multipartite examples, which also break the strict version, are computed, not in Lean.

## The question

Let a(G) be the number of acyclic orientations of a graph G. Let G + H be the join of G and H: their disjoint union, plus every edge between a vertex of G and a vertex of H. Cameron, Glass, Rekvényi and Schumacher, *Acyclic orientations and poly-Bernoulli numbers* (arXiv:1412.3685, v3 2022), state as Conjecture 3.11:

> Let G1, G2 and H be graphs. If a(G1) ≤ a(G2) then a(G1 + H) ≤ a(G2 + H).

They note that the concavity part of their Conjecture 3.10 (complete r-partite graphs) would follow from it.

## Result

**Theorem.** Conjecture 3.11 is false. It fails for H = K1 and two graphs on 5 vertices with the same number of acyclic orientations:

* G1 = K4 ∪ K1 (a 4-clique and an isolated vertex),
* G2 = a triangle xyz with two pendant edges zu and zv.

Then a(G1) = a(G2) = 24, but a(G1 + K1) = 240 and a(G2 + K1) = 216.

Since a(G1) ≤ a(G2), the conjecture would give 240 ≤ 216. In this example the two counts are equal (24 and 24), so it refutes the conjecture as stated, with ≤. The strict version (a(G1) < a(G2) implies a(G1 + H) < a(G2 + H)) fails too, by the complete multipartite example below (15000 < 15402 but 155520 > 154896); that example is not in Lean. The authors' Conjecture 3.10 (concavity and Turán maximality for complete r-partite graphs) stays open.

**Proof by hand.** Adding a vertex whose neighbourhood is a clique of size k multiplies a(G) by k + 1, because the chromatic polynomial gains a factor (x − k) and a(G) = |P\_G(−1)| (Stanley). So:

* a(K4 ∪ K1) = 4! = 24.
* a(G2) = 3! · 2 · 2 = 24.
* G1 + K1 is K5 with a pendant vertex at the apex, so a = 5! · 2 = 240.
* G2 + K1 is K4 (on x, y, z and the apex w) with u and v each joined to the edge zw, so a = 4! · 3 · 3 = 216.

(Taking G1 = O1 and G2 = O2, empty graphs of different orders, gives a trivial failure of the literal wording: a = 1 for both, but a(K2) = 2 < a(P3) = 4. The example above has graphs of the same order, which is the case the authors use.)

## The failure also occurs inside the authors' class

The authors apply the conjecture to complete multipartite graphs. It fails there as well, with graphs of the same order and H = K1:

| G | a(G) | a(G + K1) |
|---|---|---|
| K(4,1,1,1,1) | 15000 | 155520 |
| K(3,3,2) (Turán graph T(8,3)) | 15402 | 154896 |

So a(K(4,1,1,1,1)) < a(K(3,3,2)), but a(K(4,1,1,1,1,1)) > a(K(3,3,2,1)). Another pair, with H = 2K1: a(K(5,1,1,1)) = 6144 < a(K(4,4)) = 6902, but a(K(5,2,1,1,1)) = 858120 > a(K(4,4,2)) = 822954. These values were computed two ways: by Stanley's formula a(G) = |Σ\_k (−1)^k k! s\_k(G)|, where s\_k counts partitions of the vertices into k independent sets, and independently by deletion–contraction (scripts/deletion\_contraction\_check.py). They are not in Lean.

Computed, not proved: among graphs of the same order, the smallest violations have 5 vertices (none on 4 or fewer, for H with at most 3 vertices). The maximality part of Conjecture 3.10 (the Turán graph maximises a among complete r-partite graphs on n vertices) holds for every n ≤ 30. That conjecture stays open; this note does not touch it.

## Lean

`lean/JoinAO.lean` (235 lines, sha256 4f09d832…) compiles with Lean 4.36 and Mathlib in about 2 minutes. `#print axioms AO.conjecture_3_11_false` reports only `propext`, `Classical.choice` and `Quot.sound`. It uses no `native_decide`: the four counts are checked by the kernel with `decide +kernel`.

Definitions:

* A graph is a `SimpleGraph (Fin n)`. An orientation chooses a direction for each edge (one bit per edge, with the edges listed as pairs u < v).
* An orientation is acyclic when its arc relation R has no directed cycle, that is, `Relation.TransGen R v v` fails for every v.
* `aoCount G` is the number of acyclic orientations. `join G H` is the graph on `Fin (n + k)` with G on the first n vertices, H on the last k, and every cross edge.

The proof turns acyclicity into a finite test: a finite digraph has a directed cycle if and only if some nonempty vertex set gives each of its vertices an out-arc inside the set (`acyclic_iff`). It then encodes vertex sets as bit masks (`cycB_iff`).

The main theorem:

```lean
theorem AO.conjecture_3_11_false :
    ¬ ∀ (G H : SimpleGraph (Fin 5)) (K : SimpleGraph (Fin 1)) [DecidableRel G.Adj]
        [DecidableRel H.Adj] [DecidableRel K.Adj],
        AO.aoCount G ≤ AO.aoCount H → AO.aoCount (AO.join G K) ≤ AO.aoCount (AO.join H K)
```

It also contains `a_G₁ : aoCount G₁ = 24`, `a_G₂ : aoCount G₂ = 24`, `a_G₁_join : aoCount (join G₁ K₁) = 240` and `a_G₂_join : aoCount (join G₂ K₁) = 216`. The multipartite examples are not in Lean.

## Earlier claims

None found. We searched GitHub issues and code by arXiv id and topic, and indexes of AI-written preprints and results; there the only acyclic-orientation papers are asymptotics for complete multipartite graphs, following Sun, arXiv:2605.04006. Google DeepMind's Lean formalization of the paper (formal-papers-2014, December 2026) states Conjecture 3.11 as an open proposition. We also screened all 18 OpenAlex citers of the paper (the 14 on arXiv in full text), and read the relevant ones:

* Sun, arXiv:2605.04006.
* Blagoev, arXiv:1808.02787.
* Khera–Lundberg–Rodriguez–Corcoran, arXiv:2611.19164.
* Khrulev, *Fourteen problems of Cameron and collaborators*, Zenodo 25497447. It treats part (c) of the Hanging Curtains conjecture but not Conjecture 3.11.

Not read: Schumacher's City, University of London thesis, because its repository blocked automated access.

## Scripts

* `scripts/deletion_contraction_check.py`: independent recount of the multipartite values by deletion–contraction.

The exhaustive searches mentioned above (graphs with up to 6 vertices, complete multipartite graphs up to 30 vertices) were run with separate scripts that are not included.
