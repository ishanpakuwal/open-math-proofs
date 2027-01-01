# Regular weighted bipartite graphs with exponentially large denominators

**AI-assisted proof (Claude)**

## The question
Maria Chudnovsky, Patrick Hompe, Alex Scott, Paul Seymour and Sophie Spirkl, "Concatenating bipartite graphs", Electron. J. Combin. 29(2) (2022), P2.47, doi 10.37236/8451; arXiv 1902.10878 (v3, Dec 2020), section "Peaceful coexistence".

A weighted graph is *x-regular* via a bipartition (A, B) if |A| = |B|, every weight is positive, the 0/1 adjacency matrix between A and B is nonsingular, the weights on each side sum to 1, and every vertex has total neighbour weight exactly x. Its *order* is |A|. The paper shows the order of p/q is at most q, and, via Hadamard's inequality, that q ≤ (n+1)^((n+1)/2) at order n. It then says:

> "We do not know whether there are weighted bipartite graphs with order n that are p/q-regular (in lowest terms), where q is exponentially large in n."

## Answer: yes
**Theorem.** For every n ≥ 1 there is an F_n/F_(n+1)-regular weighted bipartite graph of order n, where F is the Fibonacci sequence (F_1 = F_2 = 1). The fraction is in lowest terms, and F_(n+1) ≥ φ^(n−1) ≥ 2^((n−1)/2).

**Construction (one step).** Let H be x-regular via (A, B), with biadjacency matrix M and weights a, b. Form H′:
- Take the bipartite complement of H between A and B (biadjacency J − M).
- Add a new vertex a₀ to A, joined to every old vertex of B.
- Add a new vertex b₀ to B, joined to every old vertex of A. a₀ and b₀ are not adjacent.
- Give the new vertices weight x/(1+x), and multiply the old weights by 1/(1+x).

Then H′ is y-regular with y = 1/(1+x), and its order is one more than H's.

**Check.**
- The weights are positive and each side sums to x/(1+x) + 1/(1+x) = 1.
- For an old vertex u ∈ A, its neighbour weight is (1 − x)/(1+x) (old B, complemented) + x/(1+x) (b₀) = 1/(1+x).
- For a₀ it is 1/(1+x) (all of old B). B is the same by symmetry.
- Nonsingular: suppose M′(v, t) = 0. The a₀ row gives Σv = 0. The old rows then give Mv = t·1 = M((t/x)b), so v = (t/x)b. Then 0 = Σv = t/x, so t = 0 and v = 0.

Start from a single edge (x = 1, order 1). Then x ↦ 1/(1+x) gives 1, 1/2, 2/3, 3/5, 5/8, …, F_n/F_(n+1) at order n. Consecutive Fibonacci numbers are coprime. So q = F_(n+1) grows like φ^n. This is consistent with the paper's example that the order of 2/5 is at most 4: here 3/5 has order 4, and 2/5 = 1 − 3/5.

## Lean
lean/ExponentialDenominator.lean, about 180 lines, standard axioms only. Run it with `lake env lean` in a Mathlib v4.36.0 checkout.
- `WBG.exponential_denominator`: for every m ≥ 1 there are a finite type α with |α| = m, a 0/1 matrix M with det M ≠ 0, and positive weights a, b summing to 1, with every row and every column of neighbour weight p/q, gcd(p, q) = 1 and q ≥ 2^((m−1)/2).
- `WBG.exists_fib` gives the exact value F_m/F_(m+1).
- The definition `IsReg` is the paper's definition, written for the biadjacency matrix.

code/check.py builds the family and checks every condition exactly up to order 15.

## Remarks
- The value in terms of determinants: by the matrix determinant lemma, det(M − J) = det M·(1 − 1ᵀM⁻¹1), so x = det M / (det M − (−1)^n det(J − M)), where J − M is the bipartite complement. Exhaustive search over all 0/1 matrices (code/ex.c) gives the largest denominator at each order: 1, 2, 3, 5, 9, 17 for n = 1, …, 6 (the Fibonacci family gives 1, 2, 3, 5, 8, 13).
- Only exponential growth is shown. The gap between φ^n and the Hadamard bound (n+1)^((n+1)/2) remains.
- By the paper's theorem that φ(x,y) = x iff there is an x-regular graph of order at most 1/y, this gives φ(x, y) = x for x = F_n/F_(n+1) and y = 1/n.

## Earlier claims
- Related work (credited): Alon and Vu, "Anti-Hadamard matrices, coin weighing, threshold gates and indecomposable hypergraphs" (J. Combin. Theory Ser. A 1997), Section 3.5: 0/1 matrices D with a unique nonnegative solution of Dx = 1 whose common denominator is 2^((1/2) n log n − O(n)). They deal with one side only and do not give the two-sided regular graphs or the value 1ᵀM⁻¹1 in lowest terms. Also Graver, and Huckemann–Jurkat–Shapley, on 0/1 systems with large denominators.
- OpenAlex: 2 citing works, both Zenodo 2026. Kriebel, 10.5281/zenodo.23127645, settles the ψ-symmetry question, a different one. The other is unrelated (short directed cycles).
- graph-theory-AI/Graph-Theory-LLM-Proofs (catalogue at mlelarge.github.io/graph-conjectures) lists two problems from this paper: the Kneser-type formula and ψ-symmetry. Not this one.
- GitHub issues, code and README searches for the arXiv id and title: nothing else. He's index (topic words), MathNotSlop, 12fn/open-math-progress and ddanila/lefttosolve: nothing.
- DataCite (Zenodo records, deleted ones included), trureturing issues, and searches on completely mixed 0/1 matrix games: nothing. We found no earlier answer.
- Not read: the EJC journal text (combinatorics.org is unreachable). arXiv v3 (Dec 2020) is the merged final version, and it contains the quoted sentence.

## Rerunning the checks

In `code/`: `python3 check.py` (needs sympy) checks the family up to order 15; `gcc -O2 -o ex ex.c && ./ex 5` is the exhaustive search for the largest denominator at order 5 (order 6 takes much longer).
