# LexCycle is not polynomially bounded on connected cocomparability graphs, and the Dusart–Habib conjecture is false

**AI-assisted proof (Claude)**

In short:
- Dusart and Habib conjectured that on every cocomparability graph, repeated LexBFS⁺ sweeps end in a cycle of length 2.
- **Main theorem.** For every k ≥ 3 we give a connected cocomparability graph G\_k on 4k + 2 vertices and a cocomparability ordering S of it. The LexBFS⁺ sweeps from S return to S after exactly 4k sweeps and not before. So LexCycle(G\_k) ≥ 4k, and no constant bounds LexCycle on connected cocomparability graphs. All of this is proved in Lean for every k.
- **Corollary (in Lean).** LexCycle is not bounded by any polynomial on connected cocomparability graphs. For every d there is a connected cocomparability graph on n ≥ 2 vertices, with a cocomparability ordering from which every eventual period of the sweeps is larger than n^d. The sharper rate, LexCycle ≥ exp((1/2 − o(1))·√(n ln n)) for infinitely many n, is proved in Lean up to a final prime-number estimate, which is by hand.
- **A 10-vertex example.** The conjecture already fails on a 10-vertex cocomparability graph, where every starting ordering ends in a 4-cycle (Lean for the cycle).

## The conjecture

Conjecture 1.2 in P. Charbit, M. Habib, L. Mouatadid, R. Naserasr, "A new graph parameter to measure linearity" (J. Graph Theory 2023, doi 10.1002/jgt.22929; COCOA 2017; arXiv 1702.02133 v5, October 2022), attributed there to Dusart and Habib [9]:

> "Conjecture 1.2. Given a cocomparability graph G, an arbitrary ordering σ0 of V(G), and a sequence {σi}i≥1 of LexBFS⁺ orderings of G where σi is used to break ties for σi+1, for i sufficiently large, we have σi = σi+2."

**Earlier partial results.**
- The same paper proves the conjecture for domino-free cocomparability graphs.
- Xu and Gao (DMTCS 22:4 (2020) #13, arXiv 1904.08076) prove it for (P₂∪P₃)‾-free cocomparability graphs.

**Background.** Dusart and Habib proved that σₙ is a cocomparability ordering, which is the basis of their multisweep recognition algorithm for cocomparability graphs. The conjecture concerns the cycle that the sweeps reach after that.

**Definitions used (as in the paper).**
- G is a cocomparability graph if it has an ordering such that for a ≺ b ≺ c, ac ∈ E implies ab ∈ E or bc ∈ E.
- LexBFS⁺(G, σ) is LexBFS that breaks every tie by taking the tied vertex that comes last in σ. The start is therefore the last vertex of σ.

**Questions in the same paper that the main theorem answers** (arXiv 1702.02133 v5):

> "A natural question to raise here is whether LexCycle can be bounded by some function of the asteroidal number. In order to disprove this fact, it would be enough by Proposition 2.4 to generalize the constructions of G3 and G4 to graphs with bounded asteroidal number but arbitrarily large prime LexCycle values. We do not have such a generalization yet." (end of Section 2)

> "We have no example of an asteroidal triple-free graph whose LexCycle is larger than 2, so it may be the case that Conjecture 1.2 is even true for AT-free graphs (which we note have asteroidal number 2)." (closing section)

> "Our construction suggests that perhaps LexCycle cannot be bounded by any polynomial function on the number of vertices." (closing section; Section 2 says the Starjoin construction "suggests (but does not yet prove)" this)

## Main theorem: an infinite family

**The graph G\_k** (k ≥ 3, indices in ℤ\_k). Vertices A\_i, B\_i, C\_i, D\_i (i ∈ ℤ\_k), g and f.
- A, B, C and D are cliques.
- A\_i ∼ B\_{i−1} and A\_i ∼ C\_{i−1}.
- Every B is adjacent to every C.
- B\_i ∼ D\_i, C\_i ∼ D\_i and C\_i ∼ D\_{i+1}.
- g is adjacent to all A, all B and f, and f is adjacent to g only.

G\_k has 4k + 2 vertices. It is connected, and every ordering of the form f, g, A, B, C, D (in any order inside each class) is umbrella-free, so G\_k is a cocomparability graph.

**The cycle.** For a point p with 4p odd, let O(p) list ℤ\_k by increasing circular distance to p. Put

S(x) = f, g, A[O(x)], B[O(x−1)], C[O(x−1)], D[O(x−1)].

Then LexBFS⁺(S(x)) = R(x) and LexBFS⁺(R(x)) = S(x − 1/2), where R(x) is an explicit ordering that starts with the D's. So the sweeps run through S(x), S(x − 1/2), S(x − 1), …. These orderings are pairwise distinct for the 2k values of x mod k, so from S(1/4) the least period is exactly 4k. The full hand proof is in [proof.md](proof.md). It rests on a pairwise criterion for LexBFS⁺ outputs and on the orders by circular distance. We do not claim that LexCycle(G\_k) equals 4k: every random start tried, up to k = 30, reached a cycle of length 4k, but no start was excluded.

**Lean.** [`lean/LexCycleSuperpoly.lean`](lean/LexCycleSuperpoly.lean) (5,548 lines) uses only the standard axioms (propext, Classical.choice, Quot.sound), with no `native_decide` or `bv_decide`. It also contains the corollary of the next section.
- The LexBFS⁺ code (`lexGt`, `adj`, `pick`, `relabel`, `run`, `lexPlus`) is copied verbatim from `CocompLexCycle.lean`. `Cocomp` and `G` are as in `LongCycles.lean`.
- `CocompLex.lexcycle_family`, for every k ≥ 3:
  - `G (Ek k) (4k+2)` is connected;
  - the ordering `Lt k 0` = S(1/4) is a cocomparability ordering and a permutation of the vertices;
  - `(lexPlus (Ek k) (4k+2))^[4k]` returns to it;
  - `(lexPlus (Ek k) (4k+2))^[P]` does not, for 0 < P < 4k.
- `CocompLex.lexcycle_unbounded`: for every N there is a connected cocomparability graph and a cocomparability ordering whose sweep sequence has least period greater than N.
- **How it is proved.** A certificate theorem (`lexPlus_eq`, `crit_of_keys`) reduces "τ = LexBFS⁺(σ)" to the pairwise criterion, with orderings given by position functions. The four sweep claims are proved over ℤ on a vertex model, one lemma per pair of vertex classes, each case closed by `omega`. That part of the file is generated by the scripts in [lean-generator/](lean-generator/) (see [BUILD.md](lean-generator/BUILD.md)). The shift i ↦ i + 1 carries each claim to every x.
- **Sanity checks.** The edge list `Ek k` was compared with an independent implementation of G\_k for k = 3, 4, 5 and 7.

**What it answers.**
- **Asteroidal number.** Cocomparability graphs are AT-free (Golumbic, Monma and Trotter, 1984; classical, not in Lean), so an(G\_k) ≤ 2 while LexCycle(G\_k) ≥ 4k. LexCycle is not bounded by any function of the asteroidal number. This answers the first question quoted above.
- **AT-free graphs.** Every G\_k is an AT-free graph with LexCycle larger than 2, in answer to the closing remark quoted above. Smaller examples are the 10-vertex graph below, and AT-free graphs on 9 vertices that are not cocomparability graphs (see Consequences).
- **Polynomial bounds.** See the next section.

## Corollary: LexCycle is superpolynomial on connected cocomparability graphs

Full text in [lcm.md](lcm.md). "Not bounded by any polynomial" is a Lean theorem. Of the sharper rate, only the final prime-number estimate is by hand (see the end of this section).

- **Module lemma.** If M is a module of G (every vertex outside M is adjacent to all of M or to none of it), then LexBFS⁺(G, σ) restricted to M equals LexBFS⁺(G[M], σ restricted to M). Every vertex that separates two vertices of M lies in M, so the pairwise criterion passes to the restriction.
- **Construction.** Let H be the disjoint union of the graphs G\_p for the primes 3 ≤ p ≤ m, plus one vertex u adjacent to all others.
  - H is a connected cocomparability graph: concatenate the parts' orderings and put u anywhere.
  - Each V(G\_p) is a module of H.
- **Lower bound.** Start from an ordering whose restriction to each G\_p is S\_p(1/4). Each restriction then runs through the sweeps of G\_p and has least period exactly 4p (Lean). So the period of the cycle that H reaches is divisible by every 4p, and LexCycle(H) ≥ 4·∏p = 2e^{θ(m)}.
- **Size.** H has n = 1 + Σ(4p + 2) = (2 + o(1))·m²/ln m vertices, which gives LexCycle(H) ≥ exp((1/2 − o(1))·√(n ln n)).

**Lean (same file).**
- `CocompLex.lexPlus_crit`: the output of the verbatim LexBFS⁺ code satisfies the pairwise criterion (the converse of the certificate theorem). With a uniqueness lemma, this gives the module lemma in the form used here: `CocompLex.transfer` and `transfer_iter`, for a module that is a shifted copy of another graph, at every sweep.
- `CocompLex.lexcycle_H`, for any list ks of numbers k ≥ 3: H (vertex 0 joined to disjoint copies of the G\_k) is connected; the ordering 0 followed by the S\_k(1/4) is a cocomparability ordering and a permutation of the vertices; H has 1 + Σ(4k + 2) vertices; its sweep sequence is eventually periodic; and whenever σ\_{j+P} = σ\_j, 4k divides P for every k in ks.
- `CocompLex.lexcycle_superpoly`, for every m ≥ 3: the same graph for the odd primes 3 ≤ p ≤ m, with every such P divisible by 4·∏p.
- `CocompLex.lexcycle_centralBinom`, for every r ≥ 2: with all k = 3, …, 2r instead of the primes, H has at most 32r² vertices, and every eventual period P is divisible by every i ≤ 2r, hence by the central binomial coefficient C(2r, r), so 4^r ≤ 2r·P.
- `CocompLex.lexcycle_not_polynomial`: for every d, a connected cocomparability graph on n ≥ 2 vertices and a cocomparability ordering whose sweep sequence is eventually periodic, with every eventual period larger than n^d. This gives the rate exp(c√n), with no prime number theorem.
- By hand: the estimate ∏p = e^{θ(m)} with θ(m) ∼ m and n ∼ 2m²/ln m, which turns 4·∏p into the sharper exp((1/2 − o(1))·√(n ln n)).

This answers the polynomial question quoted above, inside connected cocomparability graphs. The lcm idea is the authors' Proposition 2.4 (Starjoin), and we checked their proof: its key step is the module lemma. Applied to the G\_p, the Starjoin gives the same bound for general graphs. A Starjoin of three or more graphs has asteroidal number at least 3, though, so it is not a cocomparability graph, which is why we use a universal vertex instead.

## A 10-vertex counterexample


Vertices 0, …, 9, with the 21 edges

04, 06, 07, 08, 14, 25, 26, 27, 28, 29, 35, 37, 39, 46, 48, 49, 58, 69, 78, 79, 89

(graph6 `I?otTalMw`). The graph is connected, and its degrees are 1, 3, 3, 4, 4, 5, 5, 5, 6, 6.

**Cocomparability.** The ordering 1 4 0 6 8 9 7 2 5 3 is a cocomparability ordering. So are the other three orderings of the cycle below.

**The 4-cycle.** Starting from σ₀ = 1 4 0 6 8 9 7 2 5 3, the sweeps give:
- σ₁ = 3 5 7 9 2 8 0 6 4 1
- σ₂ = 1 4 6 0 9 8 2 7 3 5
- σ₃ = 5 3 2 8 7 9 6 0 4 1
- σ₄ = σ₀

So σᵢ₊₂ ≠ σᵢ for every i, and the conjecture fails for this σ₀.

**Computer facts, not in Lean.**
- The graph has 116 LexBFS orderings, and G\_lex is a single circuit of length 4 with trees attached. So every starting ordering fails, and LexCycle(G) = 4.
- The graph contains an induced domino, as it must, since the paper proves the domino-free case.
- **Smallest size.**
  - Every graph on at most 7 vertices has LexCycle 2.
  - Every connected AT-free graph on 8 vertices has LexCycle 2, checked from all 8! starting orderings. Cocomparability graphs are AT-free, so this covers them.
  - On 9 vertices, a random-start search over all connected AT-free graphs found no cocomparability example. That search was not exhaustive.
  - On 10 vertices, the same search over all 1,445,541 connected AT-free graphs found 133 graphs with LexCycle 4, and 36 of them are cocomparability graphs ([`scripts/atfree10_lexcycle4.g6`](scripts/atfree10_lexcycle4.g6)). The one above has the fewest edges.
- Two independent implementations of LexBFS⁺ agree. One uses labels ([`scripts/search_small_graphs.py`](scripts/search_small_graphs.py)). The other uses partition refinement ([`scripts/pr.py`](scripts/pr.py)), which also agrees with the first on 3,000 random graphs. Cocomparability was checked both by an explicit ordering and by a SAT test for transitive orientability of the complement ([`scripts/cocomp.py`](scripts/cocomp.py)).

**Lean (10-vertex graph).**

[`lean/CocompLexCycle.lean`](lean/CocompLexCycle.lean) uses only the standard axioms (propext, Classical.choice, Quot.sound).

- `lexPlus` is LexBFS⁺, as in our earlier files on the same paper. Labels are lists of visit numbers n, n−1, … compared lexicographically, and ties go to the latest vertex in σ.
- `four_cycle` proves the 4-cycle by `decide +kernel`.
- `Cocomp σ` is the paper's ordering condition. `cocomp_c1` proves that σ₀ satisfies it and is a permutation of the 10 vertices.
- Headline `CocompLex.dusart_habib_fails`: `(Cocomp c1 ∧ c1.Perm (List.range 10)) ∧ ∀ i, (lexPlus E 10)^[i + 2] c1 ≠ (lexPlus E 10)^[i] c1`.

## Further cases: every even length from 4 to 24, and 90

Before the family was found, we searched small graphs. Connected cocomparability graphs with sweep cycles of every even length from 4 to 24, and of length 90, are proved in Lean. They are superseded by the family, which gives every multiple of 4 from 12 on, but they include the lengths 6, 10, 14, 18 and 22, which the family does not give.

Graphs in graph6 format (the edge lists are also in `LongCycles.lean`):

- Least period 4, 10 vertices: `I?otTalMw` (the counterexample above)
- Least period 6, 12 vertices: `KwC[i\rjzv{J`
- Least period 8, 15 vertices: `NKYRPcNs[^i~N~z^lU?`
- Least period 10, 16 vertices: `` OQUaqsp`yN|FJ^fne~}pv ``
- Least period 12, 17 vertices: `` PwCWw|]`zFmrvFM~tnzr~gHc ``
- Least period 14, 17 vertices: `PwCWw|]bZRfNtfZfs~zf~mn{`
- Least period 16, 18 vertices: `QwCWw|]bZRfNtfZfs~zf~mn|V|g`
- Least period 18, 19 vertices: `RwCWw|]bZRfNtfZfs~zf~mn|V|kr~w`
- Least period 20, 23 vertices: `VwCWw|]bZRfNtfZfs~zf~mn|V|kr~~@]hl~}WCir?dU?`
- Least period 22, 23 vertices: `VwCWw|]bZRfNtfZfs~zf~mn|V|kr~~@]hl~}wIt}Z^|?`
- Least period 24, 23 vertices: `VwCWw|]bZRfNtfZfs~zf~mn|V|kr~~@]hl~}wC_qV~~_`
- Least period 90, 36 vertices: the 18 and 10 graphs side by side, plus one vertex adjacent to all others.

The graphs for 6 to 18 were found by adding one vertex at a time and keeping graphs whose longest cycle grew. The graphs for 20 to 24 came from a beam search from the 18 graph: each new vertex copies the neighbourhood of an existing vertex with up to three changes, and the best cocomparability graphs are kept at each size. Two further sizes (24 and 25 vertices, about 3 million graphs) gave nothing longer than 24.

**Lean.** [`lean/LongCycles.lean`](lean/LongCycles.lean) (separate file; `CocompLexCycle.lean` is unchanged) uses only the standard axioms. For each L it proves `LongCycles.mainL`: the graph is connected (`SimpleGraph.Connected`, through a spanning-tree certificate), the given start ordering `sL` is a cocomparability ordering and a permutation of the vertices, `f^[L] sL = sL` for the LexBFS⁺ sweep `f`, and `f^[k] sL ≠ sL` for 0 < k < L. The LexBFS⁺ code is copied from `CocompLexCycle.lean`.


## Consequences in the source paper

- The paper conditionally derives a simple cocomparability recognition algorithm from Conjecture 1.2, which ends at the 2-cycle ("if Conjecture 1.2 is true, we would have the following simple…"). That consequence no longer follows from the conjecture.
- Their AT-free variant also fails. AT-free graphs reach LexCycle 4 already at 9 vertices, and 6 or 8 at 12 vertices (our computer searches; those graphs are not part of this result).

## Earlier claims

Searched and found nothing, for the 10-vertex counterexample and again (30 Dec 2026) for the unboundedness statement:
- GitHub issues for "Dusart Habib", "cocomparability LexBFS" and LexCycle;
- README and topic searches, and indexes of AI-written preprints and results;
- DataCite (cocomparability with LexBFS or multisweep);
- OpenAlex citers of both versions;
- web searches for counterexamples and for unbounded LexCycle.

Xu–Gao (2020) still treat the conjecture as open.

Not read:
- Dusart–Habib's own paper ("A new LBFS-based algorithm for cocomparability graph recognition", Discrete Appl. Math. 2017), where the conjecture first appears;
- the typeset J. Graph Theory text;
- the theses of Dusart, Mouatadid (2018) and Mamcarz, HAL thesis tel-02462270, and Charbit's habilitation (its LexCycle chapter).

For trees, where the conjecture is true, and split graphs, where it fails, see [the companion result](../lexbfs-plus-trees-and-split-graphs/writeup.md).
