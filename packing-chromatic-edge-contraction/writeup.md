# Subdividing one edge can lower, and contracting one edge can raise, the packing chromatic number by any amount

**AI-assisted proof (Claude)**

## The question

B. Brešar, S. Klavžar, D. F. Rall and K. Wash, *Packing chromatic number under local changes in a graph*, Discrete Math. 340 (2017) 1110–1115 ([arXiv:1608.05577](https://arxiv.org/abs/1608.05577)).

- Theorem 3.2: for every graph G and edge e, χρ(G) − 1 ≤ χρ(G|e) ≤ 2χρ(G), where G|e is G with e contracted. After it the authors write: "we are not aware of any example of a graph such that after the contraction of its edge the packing chromatic number would increase by more than 2". Their graphs S\_e(X\_n) give an increase of exactly 2.
- Theorem 2.3: ⌊j/2⌋ + 1 ≤ χρ(S\_e(G)) ≤ j + 1 when χρ(G) = j (S\_e = subdivide the edge e). Their S\_e(X\_n) show that one subdivision can lower χρ by 2; no larger drop is given.

A packing colouring with k colours is a map c : V → {1, …, k} such that two distinct vertices with the same colour i are at distance more than i. χρ(G) is the least such k.

## Result

**Theorem.** For every P ≥ 2 there is a connected graph H with an edge xy such that

  χρ(H) − χρ(S\_xy(H)) ≥ #{i ≥ 3 : i divides P + 2}.

Contracting one of the two new edges of S\_xy(H) gives back H. So, with G = S\_xy(H), one edge contraction raises χρ(G) by the same amount. Taking P + 2 = 2^(M+2) gives at least M + 1: both changes are unbounded.

Exact solver values (CP-SAT, optimal) for P = 8: χρ(S\_xy(H)) = 57, χρ(H) = 59. The bounds below are equalities for P = 4, 6, 8, 10, 14, 22 (gaps 2, 2, 2, 4, 3, 6).

This does **not** answer Problem 9(i) of the survey by Brešar, Ferme, Klavžar and Rall (Discuss. Math. Graph Theory 40 (2020), Section 8): whether one subdivision can bring χρ from j down to ⌊j/2⌋ + 1. Here the drop grows like the number of divisors of P + 2, while χρ(H) grows like P², so the drop is far from halving.

## The graph

Cliques C\_0, …, C\_P, each with P + 2 private vertices. For 2 ≤ m ≤ P a cut vertex s\_m belongs to both C\_{m−1} and C\_m. A vertex x belongs to C\_0, a vertex y belongs to C\_1, and xy is an edge. In G = S\_xy(H) the edge xy is replaced by the path x, m, y.

Give clique C\_j the position pos(j) = 0 for j = 0 and j + 2 for j ≥ 1 (in G the link x, m, y adds two steps between C\_0 and C\_1).

**Distances in G (from below).** For private vertices u ∈ C\_j, v ∈ C\_l with j < l: d\_G(u, v) ≥ pos(l) − pos(j) + 1. Proof: the function L with L(private of C\_c) = pos(c) + 1, L(s\_m) = pos(m), L(x) = 1, L(m) = 2, L(y) = 3 changes by at most 1 along every edge, and every neighbour of u has L ≤ L(u). So g = max(0, L − pos(j)), with g(u) = 0, grows by at most 1 per edge, and g(v) = pos(l) − pos(j) + 1.

**Upper bound for G.** Colour i (1 ≤ i ≤ P + 2): one private vertex of every clique C\_j with i | pos(j), and also the subdivision vertex m for i = 1. Two such private vertices have pos differing by a nonzero multiple of i, so are at distance at least i + 1. m is at distance at least 2 from every private vertex. Each clique needs at most P + 2 private vertices for this. Every other vertex gets its own new colour. Counting the classes: colour 1 has P + 2 vertices, colour 2 has (P + 2)/2 (P even; position 2 does not occur), colour i ≥ 3 has ⌊(P + 2)/i⌋ + 1.

**Distances in H (from above).** Put e(private of C\_0) = 0, e(x) = e(y) = 1, e(private of C\_j) = j + 1 (j ≥ 1), e(s\_m) = m. Then for i ≥ 2, any two vertices at distance more than i in H satisfy |e(u) − e(v)| ≥ i. Proof: explicit walks through the spine y, s\_2, …, s\_P, with each vertex joined to the spine by at most 2 edges (the private vertices of C\_0 through x), plus: two vertices of one clique are at distance at most 1.

**Packing bound for H.** e takes values in 0, …, P + 1, so ⌊e/i⌋ is injective on an i-packing: ρ\_i(H) ≤ ⌊(P + 1)/i⌋ + 1 for i ≥ 2, and ρ\_1(H) ≤ P + 1 (H is covered by P + 1 cliques). Since the colour classes of an optimal colouring are packings, |V(H)| ≤ χρ(H) + P + Σ\_{i=2}^{P+1} ⌊(P + 1)/i⌋.

**Difference.** |V(G)| = |V(H)| + 1. Comparing term by term: colour 1 gains 1 (P + 2 against P + 1, which pays for the extra vertex m), colour 2 gains nothing, and colour i ≥ 3 gains ⌊(P + 2)/i⌋ − ⌊(P + 1)/i⌋, which is 1 exactly when i | P + 2.

## Remark: a sharper contraction example

For contraction alone, a chain of P + 1 cliques with shared cut vertices s\_1, …, s\_P (each clique with P private vertices), contracting s\_1 s\_2, raises χρ by at least τ(P) − 2 (τ = number of divisors). Exact values: P = 6: 41 → 43; P = 8: 60 → 62. Proof as above with positions j and e = position of the right clique. Not in Lean.

## Lean

[lean/PackingContraction.lean](lean/PackingContraction.lean) (952 lines, Lean 4.36.0 + Mathlib v4.36.0, standard axioms only: propext, Classical.choice, Quot.sound).

- Definitions: `IsPacking G k c` (colours 1..k, same colour i ⇒ `i < G.dist u v`), `packChrom G = sInf {k | ∃ c, IsPacking G k c}`, `subdivide H x y` (new vertex `none`), `contract G u v` (vertex set `{w // w ≠ v}`, with v merged into u).
- `PackC.subdivision_unbounded (M)`: ∃ finite connected H and edge xy with `packChrom (subdivide H x y) + M ≤ packChrom H`.
- `PackC.contraction_unbounded (M)`: ∃ finite connected G and edge uv with `packChrom G + M ≤ packChrom (contract G u v)`.
- Both use the graph above with P = 2^(M+2) − 2; `contractIso` shows that contracting x and the subdivision vertex gives back H.

## Earlier claims

None found for unbounded changes. Searched: GitHub issues, code and READMEs (arXiv id, "packing chromatic", contraction, subdivision), indexes of AI-written preprints and results, DataCite (Zenodo), OpenAlex title search, the 57 works citing the paper (by title), the 2020 survey (Section 4.3 repeats the bounds; Problem 9(i) is the halving question above), arXiv 1904.10212, 2505.17369, 2508.08691.

Related: vinnor/proof-ledger, conjectures/packing-no-all-weak-edges: on the 37-vertex hexagonal mesh H₄ (χρ = 26), subdividing any one edge gives 24, a drop of 2 at every edge. That answers a different question of the same paper (graphs with only weak edges) and does not give a drop larger than 2.

## Scripts

- [scripts/pk.py](scripts/pk.py): exact χρ by CP-SAT.
- [scripts/sub.py](scripts/sub.py), [sub2.py](scripts/sub2.py), [sub3.py](scripts/sub3.py): the subdivision family, packing numbers, the distance claim for H, the colouring of G and the bounds.
- [scripts/chain.py](scripts/chain.py): the contraction-only family of the remark.
