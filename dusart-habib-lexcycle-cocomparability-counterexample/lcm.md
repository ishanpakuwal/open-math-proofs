# Superpolynomial LexCycle inside connected cocomparability graphs

**AI-assisted proof (Claude)**

Section 4 is proved in Lean up to the final prime-number estimate (`LexCycleSuperpoly.lean`: `transfer_iter` is the module lemma of Section 1 in the form used there, for a module that is a shifted copy of a graph; `lexcycle_H` and `lexcycle_superpoly` are the construction and its period bound). Sections 2 and 3 and the prime-number asymptotics are by hand. A weaker rate needs no prime number theorem and is fully in Lean: with all k = 3, …, 2r in place of the primes, every eventual period P is a multiple of lcm(1, …, 2r), hence of C(2r, r), so 4^r ≤ 2r·P on at most 32r² vertices (`lexcycle_centralBinom`). Hence LexCycle is not bounded by any polynomial (`lexcycle_not_polynomial`).

## 1. Module lemma

Let M be a module of G: every vertex outside M is adjacent to all of M or to none of it. Then for every ordering σ,

LexBFS⁺(G, σ) restricted to M = LexBFS⁺(G[M], σ restricted to M).

*Proof.* Write τ = LexBFS⁺(G, σ). Take a, b ∈ M with a before b in τ. Every vertex outside M is adjacent to both or to neither, so every vertex that separates a and b lies in M. By the pairwise criterion (proof.md §2) applied to τ, either:
- the first vertex before a that separates them is adjacent to a; that vertex is in M, so it is also the first separator in τ|M; or
- no vertex before a separates them, and a comes after b in σ, so also in σ|M.

That is the pairwise criterion for the pair (σ|M, τ|M) in G[M]. The criterion characterises LexBFS⁺ uniquely, which gives the lemma. ∎

## 2. Checking Proposition 2.4 of Charbit, Habib, Mouatadid and Naserasr (lcm)

arXiv 1702.02133 v5, Proposition 2.4: LexCycle(Starjoin(G\_1, …, G\_k)) ≥ lcm |C\_i|. Their proof is correct. The key step is their sentence "σ\_j^H[G\_i] = LexBFS⁺(G\_i, σ\_{j−1}^i)". It holds because V(G\_i) is a module of the Starjoin: the only vertex outside V(G\_i) with a neighbour in it is g\_i, which is universal to G\_i. So it is the module lemma above. The remaining step: the restricted sequence on G\_i starts on the cycle C\_i, so it is purely periodic with least period |C\_i|. Hence every period of the eventual cycle of H is a multiple of every |C\_i|.

A Starjoin of k ≥ 3 graphs has asteroidal number at least k (their first bullet). Cocomparability graphs are AT-free (Golumbic, Monma and Trotter, 1984; classical, not in Lean). So the Starjoin itself leaves the class. Section 4 stays inside it.

## 3. Arithmetic with the Starjoin (general graphs)

Take G\_p (from LexCycleSuperpoly.lean, least period exactly 4p from S(1/4)) for the primes 3 ≤ p ≤ m. The lcm of the numbers 4p is 4·∏p = 2·e^{θ(m)} = e^{(1+o(1))m}. The vertex count is n = 1 + Σ\_p (4p + 3) = (2 + o(1)) m² / ln m. So ln n = (2 + o(1)) ln m, m² = (1/4 + o(1)) n ln n, and

LexCycle ≥ exp((1/2 − o(1)) √(n ln n)).

This settles their suggestion that LexCycle is not polynomially bounded in n, for general graphs.

## 4. The same bound inside connected cocomparability graphs

Let H be the disjoint union of G\_p over the primes 3 ≤ p ≤ m, plus one new vertex u adjacent to everything.

- **Cocomparability.** Concatenate umbrella-free orderings of the parts, then put u anywhere. Take a <σ b <σ c with ac an edge. If u ∈ {a, c}, then u is adjacent to b. If b = u, then u is adjacent to a. Otherwise a and c lie in the same part, so b lies between them in that part's ordering, and that part's ordering has no umbrella.
- **Connected**, through u.
- **Modules.** Each V(G\_p) is a module of H, since its only outside neighbour is u and u is adjacent to all of it.
- **Long cycle.** Start from any ordering σ\_0 of H whose restriction to each G\_p is S\_p(1/4). By the module lemma, the restriction of σ\_j to G\_p is the j-th sweep of G\_p from S\_p(1/4). By the Lean theorem, that sequence is purely periodic with least period exactly 4p. The sweep sequence of H is eventually periodic, since there are finitely many orderings. Its period P satisfies σ\_{j+P} = σ\_j for all large j, so 4p divides P for every p. Hence the cycle reached has length at least lcm{4p} = 4∏p.
- **Size.** n = 1 + Σ\_p (4p + 2), the same order as in Section 3.

**Theorem (finite part in Lean, asymptotics by hand).** For infinitely many n there is a connected cocomparability graph on n vertices with LexCycle ≥ exp((1/2 − o(1)) √(n ln n)). So LexCycle is not polynomially bounded on connected cocomparability graphs.

Every ordering on the cycle reached is a LexBFS⁺ output. Whether the cycle's orderings are themselves cocomparability orderings is not needed for LexCycle, and it is not claimed here.
