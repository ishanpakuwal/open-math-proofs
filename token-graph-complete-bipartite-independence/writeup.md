# Independence number of the k-token graphs of complete bipartite graphs

**AI-assisted proof (Claude)**

## The question

H. de Alba, W. Carballosa, J. Leaños and L. M. Rivera, *Independence and matching numbers of some token graphs*, Australas. J. Combin. 76(3) (2020) 387–403 (arXiv:1606.06370), state:

> **Conjecture** (3.11 in the journal, 3.12 in arXiv v3). If G is a complete bipartite graph with partition {R, B}, then α(F_k(G)) = max{|R|, |B|}.

Here F_k(G) is the k-token graph: its vertices are the k-subsets of V(G), and two are adjacent when their symmetric difference is an edge of G. F_k(G) is bipartite for bipartite G, with colour classes **R** (k-sets meeting the part R in an odd number of vertices) and **B** (the rest) (their Remark 3.1 / Proposition 3.4). They proved the case k = 2. Later papers (Rivera–Vázquez Briones, arXiv:2505.17419, 2025) reprove only k = 2, and a 2026 paper on F_k(K_{m,n}) (arXiv:2610.28936) uses only the general bound α(F_k(G)) ≤ (1/k)·C(|V|, k−1)·α(G). We found no claim of the general case.

## Result

**Theorem.** For all m, n ≥ 1 and 1 ≤ k ≤ m+n − 1,
α(F_k(K_{m,n})) = max(E, O), where E = Σ_{i even} C(m,i)C(n,k−i) and O = Σ_{i odd} C(m,i)C(n,k−i).

So the conjecture is true for every k.

## Proof

Let X (|X| = m) and Y (|Y| = n) be the parts. Sort the k-sets by level: L_i = {A : |A ∩ X| = i}, of size ℓ_i = C(m,i)C(n,k−i), for i in the interval I = [max(0, k−n), min(m, k)]. Every edge of F_k(K_{m,n}) swaps one vertex of X with one vertex of Y, so it joins L_i to L_{i+1} for some i. E and O are the sums of ℓ_i over even and odd i, and each is an independent set, so α ≥ max(E, O).

**Step 1 (each pair of consecutive levels is biregular).** For i and i+1 in I, a set in L_i has (m−i)(k−i) neighbours in L_{i+1} (add a vertex of X \ A, remove a vertex of A ∩ Y), and a set in L_{i+1} has (i+1)(n−k+i+1) neighbours in L_i. Both numbers are positive. Counting edges, ℓ_i(m−i)(k−i) = ℓ_{i+1}(i+1)(n−k+i+1).

Hence, for S ⊆ L_i, the neighbourhood N(S) ∩ L_{i+1} has at least |S|·(m−i)(k−i)/((i+1)(n−k+i+1)) = |S|·ℓ_{i+1}/ℓ_i elements. The same holds downwards. (This is the normalized matching property.)

**Step 2 (reduction to a path).** Let J be independent, J_i = J ∩ L_i and x_i = |J_i|/ℓ_i ∈ [0,1]. J_{i+1} avoids N(J_i), so |J_{i+1}| ≤ ℓ_{i+1} − |N(J_i) ∩ L_{i+1}| ≤ ℓ_{i+1}(1 − x_i), that is, x_i + x_{i+1} ≤ 1. So |J| = Σ ℓ_i x_i ≤ max{Σ ℓ_i x_i : 0 ≤ x ≤ 1, x_i + x_{i+1} ≤ 1}. This polytope is the fractional stable-set polytope of a path, a bipartite graph, so it is integral. The maximum is therefore the largest total weight W of an independent set of the path on I with weights ℓ_i.

**Step 3 (unimodal weights).** (C(m,i))_i and (C(n,k−i))_i are log-concave, with no internal zeros on I, so ℓ_i is log-concave and therefore unimodal on I, with a peak p. Take an independent set P of the path with maximum weight and, among those, the fewest gaps of two or more unchosen positions between chosen ones.
- A gap of three or more lets us add a position, which does not lower the weight; the same goes for two unchosen positions at either end.
- Take a gap of exactly two, at positions j and j+1. If j ≤ p, shift every chosen position < j one step to the right: it stays independent, the new positions are still ≤ p, so no weight goes down, and the gap disappears without creating a new internal one. If j ≥ p+1, shift every chosen position > j+1 one step to the left, symmetrically.

So some maximum-weight P has all gaps equal to 1 and at most one unchosen end position, so it is all even or all odd positions of I. Hence W = max(E, O) and α ≤ max(E, O). ∎

(Equivalently, by König's theorem F_k(K_{m,n}) has a matching that saturates its smaller colour class.)

## Checks

`check.py` computes α(F_k(K_{m,n})) by maximum bipartite matching (König) for all 1 ≤ m ≤ 6, m ≤ n ≤ 7, 1 ≤ k ≤ m+n−1 with C(m+n,k) ≤ 4000, and compares it with max(E, O). No mismatches (`check_output.txt`).

## Status

Proved: the conjecture for all m, n, k. Prior claims: none found (arXiv citing papers through Dec 2026, GitHub code search, Zenodo, the 10m-u open-problems catalog).

## Lean check

`TokenGraph.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound).

**Checked in Lean, with nothing assumed.**

- `Token.indepNum_eq`: for all m, n and every k ≤ m + n, the independence number of the k-token graph of K_{m,n} equals max(|E|, |O|). The two classes E and O are the k-sets that meet X in an even or an odd number of points. This is the conjecture as printed.
- `Token.Ev_card` and `Token.Od_card` give the binomial sums for E and O.

The token graph is defined literally: its vertices are the k-subsets of Fin m ⊕ Fin n, and two are adjacent when their symmetric difference is {x, y} with x in X and y in Y. The independence number is the largest size of an independent family.

**The Lean route.** Step 1 is the same double counting. It is done with Mathlib's `card_mul_le_card_mul`, together with ℓ_i(m−i)(k−i) = ℓ_{i+1}(i+1)(n−k+i+1), which comes from the level counts ℓ_i = C(m,i)C(n,k−i). Steps 2 and 3 do not use the polytope or the shifting argument. They are replaced by an explicit dual certificate. Put A_j = ℓ_j − ℓ_{j−1} + ℓ_{j−2} − ⋯ from each end toward the peak. Then Σ ℓ_i x_i ≤ Σ A_i(x_i + x_{i+1}) + (a peak term), and the two possible totals are exactly E and O. Unimodality is proved from the fact that (m−i)(k−i) − (i+1)(n−k+i+1) decreases in i.

**Not in Lean.** Nothing in the theorem is left out. `check.py` is a separate brute-force check, which compares the independence number with max(E, O) for small m, n and k; Lean does not need it.
