# The nested chromatic number of a graph and its complement add up to at least the number of vertices

**AI-assisted proof (Claude)**

## The question

D. Cook II, *Nested colourings of graphs*, arXiv:1306.0140 (2013); published in the Australasian Journal of Combinatorics 62(1) (2015), 100–127.

A proper vertex colouring is *nested* if the vertices of each colour class can be ordered so that their open neighbourhoods increase under inclusion. The *nested chromatic number* χ_N(G) is the least number of colours in a nested colouring.

**Conjecture** (arXiv Conjecture 3.9; Conjecture 3.7 in the published version). For every finite simple graph G on n vertices, χ_N(G) + χ_N(Ḡ) ≥ n.

The published version still states this as a conjecture and gives no proof.

## Result

The conjecture is true. The proof is short.

## Proof

Following Cook, a vertex u is a *weak duplicate* of a vertex v if N(u) ⊆ N(v). Call u *dominated in G* if it is a weak duplicate of some vertex v ≠ u that is not adjacent to u. Let D(G) be the set of vertices dominated in G.

**Step 1: χ_N(G) ≥ n − |D(G)|.** Two vertices u, v in the same colour class of a nested colouring are non-adjacent, and one of N(u) ⊆ N(v) or N(v) ⊆ N(u) holds. So one of them is in D(G). Hence no colour class holds two vertices outside D(G), and the n − |D(G)| vertices outside D(G) need distinct colours.

**Step 2: what "dominated in Ḡ" means in G.** In Ḡ the open neighbourhood of u is V ∖ N_G[u], where N_G[u] = N_G(u) ∪ {u} is the closed neighbourhood. For u ≠ w we have V ∖ N_G[u] ⊆ V ∖ N_G[w] exactly when N_G[w] ⊆ N_G[u]. So u ∈ D(Ḡ) exactly when some neighbour w of u in G has N_G[w] ⊆ N_G[u].

**Step 3: D(G) and D(Ḡ) are disjoint.** Suppose v is in both. Then:
- some y ≠ v, not adjacent to v, has N(v) ⊆ N(y);
- some neighbour w of v has N[w] ⊆ N[v].

Since w ∈ N(v) ⊆ N(y), y is adjacent to w, so y ∈ N[w] ⊆ N[v]. As y ≠ v, y is adjacent to v, a contradiction.

**Conclusion.** By Step 1 applied to G and to Ḡ, and by Step 3,

χ_N(G) + χ_N(Ḡ) ≥ 2n − |D(G)| − |D(Ḡ)| ≥ 2n − n = n. ∎

## Remarks

- The bound is sharp. Cook notes that χ_N(P₄) + χ_N(P̄₄) = 4. In P₄ = a–b–c–d, D(P₄) = {a, d} (a is dominated by c, d by b) and D(P̄₄) = {b, c}.
- The proof gives the slightly stronger statement χ_N(G) + χ_N(Ḡ) ≥ 2n − |D(G) ∪ D(Ḡ)|.

## Computer check

`check_sum.py` computes χ_N exactly, as n minus a maximum matching in the bipartite graph of nested non-adjacent pairs (a minimum chain cover by Dilworth's theorem, as in Cook's Section 2). Run on all graphs with 2 to 8 vertices (from nauty `geng`), it found no counterexample. The least value of χ_N(G) + χ_N(Ḡ) − n is 0 for every n from 4 to 8.

    for n in 2 3 4 5 6 7 8; do geng -q $n | python3 check_sum.py; done

## Lean check

`NestedChromatic.lean` (Lean 4.36.0, Mathlib v4.36.0) proves the full statement with nothing assumed. There is no `sorry`, and `#print axioms NestedColouring.chiN_add_chiN_compl` lists only `propext`, `Classical.choice` and `Quot.sound`.

* The definitions follow Cook's Definitions 2.1 and 2.2 for a Mathlib `SimpleGraph` on a finite vertex type. `WeakDup G u v` means N(u) ⊆ N(v). `IsNestedIndep G I` means I is independent and has a linear order (an injective ranking into ℕ) in which v ≤ u implies that u is a weak duplicate of v. `IsNestedColouring G C`, for `C : V → Fin k`, means every colour class is a nested independent set. `chiN G` is the least such k.
* `exists_nested`: nested colourings always exist, so `chiN G` is attained (`chiN_spec`).
* `chiN_add_chiN_compl : Fintype.card V ≤ chiN G + chiN Gᶜ`.
* Steps 1 and 3 of the proof are `card_le_of_nested` and `D_disjoint`. Step 2 is used directly inside the proof of `D_disjoint`, in terms of neighbourhoods in Gᶜ.

Assumed: nothing. By hand: nothing in the theorem. The remark on P₄ and the computer check are not in Lean.

## Earlier claims

A search of the web, GitHub code and repositories, the 10m-u open-problems catalog and the kolinhuang0427 results list found no earlier proof. Only the conjecture itself, in the arXiv and journal versions, turned up.
