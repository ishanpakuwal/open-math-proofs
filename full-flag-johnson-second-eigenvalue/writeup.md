# The quotient matrix misses the second eigenvalue of the full-flag Johnson graph FJ(n, n−1)

**AI-assisted proof (Claude)**

## The question

Huang, Huang and Cioabă, *The second eigenvalue of some normal Cayley graphs of highly transitive groups* (arXiv 1808.01118; Electron. J. Combin. 26(2) 2019, P2.44), Problem 5.3:

> For 3 ≤ r < n, does the quotient matrix given in (5) always contain the second eigenvalue of the Full-Flag graph FJ(n, r) = Cay(Sₙ, RP(r))?

Their definitions:

- A permutation σ of [n] is **m-reducible** if the finest partition of [n] into contiguous blocks I₁, …, I\_m with σ(I\_i) = I\_i has m blocks.
- RP(r) is the set of (n − r)-reducible permutations. Dai showed that FJ(n, r) ≅ Cay(Sₙ, RP(r)).
- Cay(Γ, T) has the edges {γ, τγ} with τ ∈ T.
- The quotient matrix (5) is B = (b\_st), where b\_st is the number of elements of T that map t to s. It comes from the equitable partition of Sₙ into the cosets Γ\_{t,i} = {γ : γ(t) = i}, so every eigenvalue of B is an eigenvalue of the graph. B is symmetric, and its largest eigenvalue is the degree |T|.

"Second eigenvalue" means the second largest eigenvalue. These graphs are connected, so it is the largest eigenvalue below the degree.

## The result

**The answer is no.** For r = n − 1 the connection set RP(n−1) is the set of indecomposable permutations (one block only).

**Theorem (n = 4, r = 3; complete in Lean).** RP(3) ⊂ S₄ has 13 elements. Cay(S₄, RP(3)) is 13-regular on 24 vertices:

- 13 is a simple eigenvalue and every eigenvalue is at most 13;
- 1 + √2 is an eigenvalue, so the second eigenvalue λ₂ satisfies 1 + √2 ≤ λ₂ < 13;
- B = [[0,3,4,6],[3,3,3,4],[4,3,3,3],[6,4,3,0]] has characteristic polynomial (x − 13)(x + 1)(x² + 6x − 1), so its eigenvalues are 13, −1 and −3 ± √10 ≈ 0.162, −6.162;
- hence λ₂ is not an eigenvalue of B.

Numerically λ₂ = 1 + √2 exactly (multiplicity 3), against λ₂(B) = −3 + √10 ≈ 0.1623.

**Computed for n = 5 to 10 (floating point, not in Lean).**

| n | \|RP(n−1)\| | λ₂ of the graph | λ₂(B) |
|---|---|---|---|
| 4 | 13 | 2.414214 | 0.162278 |
| 5 | 71 | 7.829288 | 0.405125 |
| 6 | 461 | 31.833884 | 1.288433 |
| 7 | 3,447 | 156.623502 | 5.961204 |
| 8 | 29,093 | ≥ 912.005 | 33.235 |
| 9 | 273,343 | ≥ 6,179.171 | 221.447 |
| 10 | 2,829,325 | ≥ 47,987.574 | 1,694.753 |

For n ≤ 7 the graph's spectrum was computed in full (scripts/f.py). For n = 8, 9, 10 the entry is the second eigenvalue of RP(n−1) acting on ordered pairs (scripts/p2.py). That action is a quotient of the regular representation, so its eigenvalues are graph eigenvalues, and this one is already far above λ₂(B) and below the degree. For n ≤ 7 the full computation shows that λ₂ is attained in the ordered-pair action. In every case λ₂ lies strictly between λ₂(B) and the degree, so it is not an eigenvalue of B.

**For 3 ≤ r ≤ n − 2 (computed, n ≤ 8, full spectrum except n = 8 with r ≥ 6 skipped):** λ₂ of the graph equals λ₂(B) in every case checked. So the question as posed fails only at its top value r = n − 1 as far as we have looked; the case r ≤ n − 2 stays open.

## The proof for n = 4

Everything is a finite check plus two short arguments.

1. *Simplicity of 13 and the bound λ ≤ 13.* If Av = 13v, take a vertex g₀ where v is largest. The 13 neighbours of g₀ have average value v(g₀), so all equal v(g₀). Every permutation is 1, an element of RP(3), or a product of two of them (diameter 2), so v is constant. For |λ| ≤ 13, compare |λ||v(g₀)| = |Σ v(h)| ≤ 13|v(g₀)| at a vertex where |v| is largest.
2. *The eigenvector.* v(g) = p(g) + q(g)√2 with integer tables p, q depending on (g(0), g(1), g(2)). The identities Σ\_{h∼g} p(h) = p(g) + 2q(g) and Σ\_{h∼g} q(h) = p(g) + q(g) for all 24 g give Av = (1 + √2)v.
3. *The quotient matrix.* B is counted directly. Cayley–Hamilton for B is the matrix identity B⁴ − 6B³ − 86B² − 66B + 13I = 0, so every eigenvalue μ of B is a root of (μ − 13)(μ + 1)(μ² + 6μ − 1). A value μ with 1 + √2 ≤ μ < 13 is not a root, since μ² + 6μ − 1 > 0 there.

Let λ₂ be the largest eigenvalue below 13 (the set of eigenvalues is finite and contains 1 + √2). Then 1 + √2 ≤ λ₂ < 13, so λ₂ is not an eigenvalue of B.

## Lean

[lean/FullFlagJohnson.lean](lean/FullFlagJohnson.lean) (single file, Lean 4.36.0 with Mathlib v4.36.0, standard axioms only: propext, Classical.choice, Quot.sound; no native\_decide).

- Definitions for general n: `prefixInv`, `blocks` (number of contiguous invariant blocks, counted as cut points k with σ{0,…,k−1} = {0,…,k−1}), `RP n r`, `cay T` (adjacency of Cay(Sₙ, T) with edges {γ, τγ}), `quot T` (the matrix (5)), `IsEig` (Mathlib's `Module.End.HasEigenvalue` for the matrix). The 13 permutations are not written into any definition.
- Kernel `decide` checks: |RP(4, 3)| = 13, every vertex has degree 13, diameter 2, the two integer eigenvector identities, the entries of B.
- Headline `FFJ.problem_5_3_fails`: 13 is an eigenvalue, its eigenvectors are constant, every eigenvalue is ≤ 13, and there is μ which is an eigenvalue, μ < 13, every eigenvalue below 13 is ≤ μ, 1 + √2 ≤ μ, and μ is not an eigenvalue of `quot (RP 4 3)`.

Not in Lean: that λ₂ equals 1 + √2 exactly (only ≥ is proved; ≥ is all the argument needs), and everything for n ≥ 5.

## Earlier claims

None found (31 December 2026):

- Problem 5.3 is quoted from arXiv 1808.01118 v2; the journal PDF could not be opened here.
- the 12 works OpenAlex lists as citing the paper. Greaves and Zhu, *Aldous property for full-flag Johnson graphs* (arXiv 2603.10406), prove the two r = 2 conjectures of the same paper (Conjectures 5.1 and 5.2), and Huang–Huang–Li (arXiv 2607.29018) cite that; neither mentions Problem 5.3 or r ≥ 3. The other citers treat normal Cayley graphs or k-cycles;
- GitHub issue, code and README searches (the arXiv id, "full-flag" and author names), indexes of AI-written preprints and results, and DataCite (Zenodo). The closest public formalization found, mathdiscoveries/cayley-graphs-second-eigenvalue, treats other conjectures (Li–Xia–Zhou) and lists this paper only as a neighbouring result.

## Files

- [lean/FullFlagJohnson.lean](lean/FullFlagJohnson.lean): the Lean proof for n = 4.
- [scripts/f.py](scripts/f.py): full graph spectrum versus B for n ≤ 7 (and r ≤ n − 2, n ≤ 8).
- [scripts/table.py](scripts/table.py): runs f.py for r = n − 1.
- [scripts/p2.py](scripts/p2.py): ordered-pair action for n = 8, 9, 10.
- [scripts/ev.py](scripts/ev.py): the exact eigenvector for 1 + √2 at n = 4 (sympy).
- [scripts/lean\_tables.py](scripts/lean_tables.py): writes the integer tables p, q used in the Lean file.
