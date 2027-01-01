# Diversity-seeking swap games: the price of anarchy for colorful edges on cylinders and tori is t/(t−1)

**AI-assisted proof (Claude)**

## The question

Li, Narayanan, Opatrny and Xu, *Diversity-seeking swap games in networks* (AAMAS 2025, doi 10.65109/atbh5937; arXiv 2502.13375), study swap games in which every agent's utility U# is the number of its neighbours of a different type. Two agents of different types may exchange places when both strictly gain; a swap equilibrium is an assignment with no such pair. With tk equitable agents of t types, the social welfare is SW(L, U#) = Σ_agents U#, and the number of colorful edges is CE(L) = SW(L, U#)/2, so both have the same price of anarchy.

Their Table 1 gives tight bounds everywhere except for U# on cylinders and tori: there both the social-welfare entry and the colorful-edges entry have a gap (the two have the same price of anarchy). The caption says: "Except the PoA of CE for U# on cylinders and tori, all other bounds are tight." For t ≥ 3 they prove (Theorems 5.8(b) and 5.9(b)):

- cylinder P_n (3-regular, 2 rows): t/(t−1) ⪅ PoA(SW, U#, P_n) ≤ t/(t−7/3);
- torus T_n (4-regular): t/(t−1) ⪅ PoA(SW, U#, T_n) ≤ min{t/(t−13/4), 4t/(3(t−1))}.

## Result

**Theorem.** Let G be a δ-regular graph with δ ∈ {3, 4}, with one agent on each vertex, and let K be the largest number of agents of one type. In every swap equilibrium,

  D := Σ_v s(v) ≤ δK,

where s(v) is the number of same-type neighbours of v. Hence SW(L, U#) = δn − D ≥ δ(n − K), and since no assignment has welfare above δn,

  PoA(SW, U#, G) = PoA(CE, U#, G) ≤ n/(n − K).

For tk equitable agents (K = k, n = tk) this is exactly t/(t − 1) for every t ≥ 2. Together with the paper's lower bounds this gives, for every t ≥ 3,

  PoA(SW, U#, P_n) ≃ PoA(CE, U#, P_n) ≃ t/(t − 1),  PoA(SW, U#, T_n) ≃ PoA(CE, U#, T_n) ≃ t/(t − 1),

which closes the open cells of Table 1. The lower bounds t/(t−1) are the paper's (Theorems 5.8(b), 5.9(b)). The bound holds on every 3- or 4-regular graph, not only on cylinders and tori. For t = 2 the paper's exact values 3/2 and 5/3 stand (for t = 2 our bound gives 2, which is weaker).

## Proof

Write n_c(v) for the number of neighbours of v of type c, s(v) = n_{type(v)}(v), and for types a, b let e(a, b) = Σ_{v of type b} n_a(v) (edge ends between the classes; e(a, b) = e(b, a), and D = Σ_a e(a, a)). Each row sums to at most δK: Σ_b e(a, b) = δ·|class a| ≤ δK.

**No-swap condition.** Let u have type a and v type b ≠ a. After the swap, u has n_a(v) − [u ~ v] same-type neighbours at v's place, and similarly for v. Both gain strictly iff n_a(v) − [u~v] < s(u) and n_b(u) − [u~v] < s(v). So in an equilibrium, for every such pair,

  (N) s(u) + [u ~ v] ≤ n_a(v) or s(v) + [u ~ v] ≤ n_b(u).

**Dominating type.** If some type a has e(b, b) ≤ e(a, b) for all b, then D = Σ_b e(b, b) ≤ Σ_b e(a, b) ≤ δK. Every case below ends by exhibiting such a type (or a similar row bound).

Let σ = max_v s(v).

*σ = δ.* Take u with s(u) = δ, of type a. For any v of type b ≠ a with s(v) ≥ 1, (N) fails (n_a(v) ≤ δ − s(v) < δ, and n_b(u) = 0 < s(v)). So every vertex outside a has s = 0, and type a dominates.

*σ ≤ 1.* Let y_a = number of vertices of type a with s = 1, so e(a, a) = y_a. By (N), for u of type a and v of type b with s(u) = s(v) = 1, n_a(v) ≥ 1 or n_b(u) ≥ 1; a counting lemma then gives e(a, b) ≥ min(y_a, y_b). Pick a with y_a maximal: it dominates.

*σ = δ − 1 (δ = 3, 4).* Fix a top u0 (s(u0) = δ − 1) of type a. By (N) applied to u0, every vertex outside a has s ≤ 1, and every vertex v outside a with s(v) = 1 either has n_a(v) ≥ δ − 1 or lies in the type c that receives u0's one outside edge. If all tops of a send their outside edge into one type c, the vertices of c contribute at most K to D and every other vertex outside a with s = 1 has at least δ − 1 neighbours in a; otherwise every vertex outside a with s = 1 has at least δ − 1 neighbours in a. In both cases, counting the edges leaving class a (at most δ|a| − e(a, a)) against these vertices, and using e(a, a) ≤ (δ − 2)|a| + (number of tops), gives D ≤ δK for δ ∈ {3, 4}.

*δ = 4, σ = 2.* This is the main case. Call vertices with s = 2 tops. Tops of different types are not adjacent (by (N) with the adjacency term). For tops u, v of different types a, b, (N) gives n_a(v) ≥ 2 or n_b(u) ≥ 2; write a ⇒ b if every top of a has at least two neighbours of type b. For any two top types, a ⇒ b or b ⇒ a, and a type points to at most one other (degree 4, s = 2). Also: if w is a top of type b with no neighbour of type a, then every vertex x of type a with s(x) ≥ 1 has n_b(x) ≥ 2 (cover lemma).

- *Three top types a, b, c.* The arrows form a cycle a ⇒ b ⇒ c ⇒ a, and for a non-top type d, the cover lemma from all three tops forces e(d, d) = 0. Rotating so that e(b, b) ≤ e(a, a), type a dominates.
- *Two top types*, a ⇒ b. Non-top types c have e(c, c) = y_c and e(a, c) ≥ 2y_c. (i) If some top of b has no a-neighbour, then e(a, a) ≤ e(b, a); either b dominates (when y_c ≤ y_b for all other c), or, with d the other type of largest y, either the row of a or the row of d bounds D by 4K. (ii) Otherwise every top of b has an a-neighbour, giving e(a, b) ≥ 2z_a + z_b (z = number of tops), and the row of a bounds D.
- *One top type a.* Split the other types into those all of whose vertices with s = 1 have at least two a-neighbours (then e(a, c) ≥ 2e(c, c)) and the set J of the rest. Each c ∈ J takes one of the two non-a edges of a top (by (N)), so |J| ≤ 2, and for c ∈ J, 2y_c + y_a ≤ e(a, c) + 2K. Cases |J| = 0, 1, 2 with the row of a finish.

The whole argument, with every inequality, is checked in Lean (below).

## Lean

`DiversitySwap.lean` (876 lines; Lean 4.36 with Mathlib). No `sorry`, no `native_decide`; `#print axioms` reports only propext, Classical.choice, Quot.sound.

- The model is defined from scratch: `util f c p` (neighbours of p with a type other than c, i.e. U#) and `Stable` (no two agents of different types both strictly gain by `Equiv.swap`). The no-swap condition (N) is derived from this definition.
- `DSG.main_bound`: for δ ∈ {3, 4}, every δ-regular finite graph, any number of types, any colouring in which every class has at most K vertices, if the colouring is stable then Σ_v s(v) ≤ δK.
- `DSG.SW_ge`: SW ≥ δ(n − K). `DSG.poa_bound`: SW(f)·(n − K) ≤ SW(equilibrium)·n for every assignment f (so OPT/SW ≤ n/(n − K)). `DSG.poa_equal_classes`: with n = tK, SW(f)·(t − 1) ≤ SW(equilibrium)·t.
- `DSG.cylinder_poa` and `DSG.torus_poa`: the same bound on the cylinder C_m □ K_2 and the torus C_m □ C_n (m, n ≥ 3), built with Mathlib's `cycleGraph` and `boxProd`, whose regularity is proved.

The matching lower bounds t/(t−1) are the paper's (Theorems 5.8(b), 5.9(b)); they are not re-proved in Lean.

## Computer checks

Every 3-, 4- and 5-regular graph up to 12 vertices (connected or not), every equitable colouring with t = 2 to 6: D ≤ δK in every swap equilibrium, often with equality. Every intermediate inequality of the case analysis was also tested on all swap equilibria of 3- and 4-regular graphs on 6 to 12 vertices (about 8.7 million), with no failure.

(The scripts for these checks are not included in this folder; the Lean proof does not depend on them.)

## What stays open

Degree δ ≥ 5 is open. The exhaustive check above found no counterexample for 5-regular graphs up to 12 vertices. The adjacency term in (N) matters: without it, the pure counting relaxation already fails for δ = 4 (a 48-vertex configuration with k = 8, t = 6 and D = 34 > 32 that satisfies the relaxed conditions but is not an actual equilibrium). So a proof for larger δ would need more than counting.

## Earlier claims

We searched for earlier claims on this question: OpenAlex (title search and all works citing the paper; the one citer is the variety-seeking swap games paper, which does not treat it), GitHub code, issue and README searches (arXiv id, title, authors, "colorful edges", "diversity-seeking", "difference-seeking"), the public collections of AI-written results we know of, Z. He's preprint index, and the authors' home pages. We found no earlier proof. Swap-local optima for graph partitioning (a swap is kept when the total improves) are a smaller set than these equilibria (a swap needs both agents to gain), so bounds for them do not imply this one. arXiv has only version 1 of the paper, and we did not find a journal version.
