# LexCycle is unbounded on connected cocomparability graphs

**AI-assisted proof (Claude)**

**Theorem.** For every k ≥ 3, the graph G\_k below is a connected cocomparability graph on 4k+2 vertices with LexCycle(G\_k) ≥ 4k. So LexCycle is unbounded on cocomparability graphs.

(Computation shows the cycle length is exactly 4k from every random start that was tried, up to k = 30. Nothing here proves that no start gives a longer cycle, so the theorem says ≥ 4k.)

## 1. The graph

Indices i are taken in Z\_k. The vertices are A\_i, B\_i, C\_i, D\_i (i ∈ Z\_k), together with g and f.

- A, B, C and D are each cliques.
- A\_i ∼ B\_{i-1} and A\_i ∼ C\_{i-1}.
- Every B\_i is adjacent to every C\_j.
- B\_i ∼ D\_i, C\_i ∼ D\_i and C\_i ∼ D\_{i+1}.
- g is adjacent to every A\_i, every B\_i and f. Vertex f is adjacent to g only.

There are no other edges. Written as neighbourhoods:

- N(A\_i) = A∖A\_i ∪ {B\_{i-1}, C\_{i-1}, g}
- N(B\_i) = B∖B\_i ∪ C ∪ {A\_{i+1}, D\_i, g}
- N(C\_i) = C∖C\_i ∪ B ∪ {A\_{i+1}, D\_i, D\_{i+1}}
- N(D\_i) = D∖D\_i ∪ {B\_i, C\_i, C\_{i-1}}
- N(g) = A ∪ B ∪ {f}
- N(f) = {g}

G\_k is connected, since f–g–A–B–C–D.

## 2. LexBFS⁺ and a pairwise criterion

LexBFS⁺(σ) builds τ one vertex at a time. At each step it takes an unvisited vertex of largest lexicographic label, where labels record the visit times of visited neighbours, earliest first. Ties are broken by taking the vertex that comes last in σ. Comparing two labels lexicographically amounts to looking at the first visited vertex adjacent to exactly one of the two vertices: the vertex adjacent to it has the larger label. If no visited vertex separates them, the labels are equal.

**Criterion.** τ = LexBFS⁺(σ) if and only if, for every pair a <\_τ b, one of these holds:
- the first vertex d <\_τ a adjacent to exactly one of a, b exists and is adjacent to a;
- no vertex before a separates a and b, and a >\_σ b.

*Proof.* At the step where τ chooses a, both a and b are unvisited. The condition says exactly that a beats b in the order (label, then σ-position) that the algorithm maximises. This order is total and strict on the unvisited vertices, so a is the algorithm's choice. Induction on the steps gives the result. ∎

## 3. Orders by circular distance

Place Z\_k on a circle of length k. For a real point p, let δ\_p(i) be the circular distance from i to p. If 4p is an odd integer, the distances δ\_p(i) for i ∈ Z\_k are exactly the k numbers 1/4, 3/4, 5/4, …, (2k−1)/4, each taken once. The integer points at distance ≤ k/2 from p are integers or half-integers away, never zero away, and two different points cannot share a distance:
- symmetric about p would need 2p ∈ Z;
- symmetric about p + k/2 would need 2p + k ∈ Z.

Write O(p) = (v\_0, v\_1, …, v\_{k-1}) for Z\_k sorted by increasing δ\_p. Then δ\_p(v\_r) = (2r+1)/4.

**Facts** (for 4p odd):

(F1) The reverse of O(p) is O(p + k/2), because δ\_{p+k/2} = k/2 − δ\_p.

(F2) For 0 ≤ r ≤ k−3, the vertices v\_r and v\_{r+2} are adjacent integers on the same side of p. Their distances differ by 1. If they were on opposite sides, their difference 2δ+1 would be an integer for a δ ∈ 1/4 + Z/2, which is impossible.

(F3) Edge midpoints. The k edges {j, j+1} of the circle have midpoints j + 1/2. Sorting the edges by the distance of the midpoint to p is the same as sorting j by δ\_{p−1/2}(j), and 4(p − 1/2) is odd. Write E\_0, E\_1, … for this order. The midpoint distances are (2m+1)/4, m = 0..k−1. Then:
- E\_0 = {v\_0, v\_1}, which straddles p;
- E\_m = {v\_{m−1}, v\_{m+1}} for 1 ≤ m ≤ k−2, the same-side edge from (F2), whose midpoint is at distance (2m+1)/4;
- E\_{k−1} = {v\_{k−2}, v\_{k−1}}, the edge straddling the antipode.

These k edges are distinct and the midpoint distances are distinct, so this is the whole list. This one statement covers odd and even k alike. The two ends of the zigzag are just the two straddling edges.

## 4. The cycle

Fix x with 4x odd. Put y = x − 1 + k/2, so 4y is odd. For a class X, write X[O(p)] for X listed in the order O(p).

- S(x) = f, g, A[O(x)], B[O(x−1)], C[O(x−1)], D[O(x−1)].
- R(x) = D[O(y)], then the merge M, then a\_0, a\_1, g, a\_2, …, a\_{k−1}, f. Here (a\_r) = O(y + 1/2) gives the A's.

With (b\_r) = O(y) and (c\_r) = O(y − 1/2), the merge is

M = C\_{c\_0}, C\_{c\_1}, B\_{b\_0}, C\_{c\_2}, B\_{b\_1}, …, C\_{c\_{k−1}}, B\_{b\_{k−2}}, B\_{b\_{k−1}}.

**Claim 1.** LexBFS⁺(S(x)) = R(x).
**Claim 2.** LexBFS⁺(R(x)) = S(x − 1/2).

Both claims were also checked by computer for every k ≤ 40 and every x.

### Proof of Claim 1 (σ = S(x))

1. **D phase.** The first vertex is the last vertex of σ. That is the D farthest from x−1, which is the D nearest y. While D's are being visited, every unvisited D is adjacent to every visited D. A vertex outside D has at most two D-neighbours. So in a pair (D, non-D), the first separating visited vertex, if there is one, is a visited D adjacent to the D only. If there is none, σ puts D last. Either way all D's come first. Two D's are never separated, since all visited vertices are D's in a clique. So the D's come out in reverse σ-order, which is O(y) by (F1). This is D[O(y)].

2. **B and C before A, g, f.** Every B and every C has a D-neighbour, while A, g and f have none. So the first separating vertex is a D adjacent to the B or C vertex.

3. **Order inside B ∪ C.** Every two vertices of B ∪ C are adjacent (B and C are cliques and B–C is complete). So once a vertex of B ∪ C is visited, it never separates two others. Their order is decided by D-neighbours alone, with all D's already visited. Let ρ(i) be the position of D\_i in the D phase, so ρ(b\_r) = r. The D-set of B\_j is {D\_j}, with key (ρ(j)). The D-set of C\_j is {D\_j, D\_{j+1}}, with key the sorted pair. A vertex comes earlier when its key is lexicographically smaller. If one key is a proper prefix of the other, the longer key comes earlier, because its extra D separates the two in its favour. No two keys are equal, so σ is never consulted.

   C\_j corresponds to the edge {j, j+1}. By (F3) with p = y, the C's in key order have keys (0,1), (0,2), (1,3), …, (k−3, k−1), (k−2, k−1). In vertex terms these are C\_{c\_0}, C\_{c\_1}, … with (c\_r) = O(y − 1/2). Merging with the B-keys (0), (1), …, (k−1) by the rule above gives

   (0,1) < (0,2) < (0) < (1,3) < (1) < … < (k−3,k−1) < (k−3) < (k−2,k−1) < (k−2) < (k−1).

   This is exactly M.

4. **A, g, f.** The remaining vertices are separated only by B ∪ C vertices (no D touches them). A\_i has neighbours C\_{i−1} and B\_{i−1} there; g has all of B; f has none.
   - C\_j precedes B\_j in M, since the key of C\_j starts with at most ρ(j). So the first separating vertex for A\_i versus A\_l is the earlier of C\_{i−1} and C\_{l−1}. The A's are therefore ordered as the C's, shifted by one: by δ\_{y−1/2}(i−1) = δ\_{y+1/2}(i), which is O(y + 1/2).
   - A\_i versus g: M starts C\_{c\_0}, C\_{c\_1}, B\_{b\_0}. If C\_{i−1} is one of the first two, A\_i wins. Otherwise B\_{b\_0} separates them in favour of g, unless B\_{b\_0} = B\_{i−1}. That happens only when i−1 = b\_0 = v\_0. But then the edge {v\_0, v\_0+1} is E\_0 or E\_1, so C\_{i−1} is among the first two after all.
   - So exactly two A's (a\_0, a\_1) precede g, and g precedes the rest.
   - f is separated from every A by B ∪ C vertices, and f has none of them, so f is last.

   ∎

### Proof of Claim 2 (σ = R(x))

1. Nothing is visited yet, so all labels are equal. The last vertex of σ is f, so f is chosen first. Its only neighbour g comes second.

2. **A's next.** After g, the vertices with label {g} are A ∪ B. If an A and a B are not yet separated, σ decides, and A's come after B's in σ.
   - The first A visited is adjacent to every other A and to only one B.
   - After two A's have been visited, every remaining A is separated from every B by a visited A, since a B has only one A-neighbour.
   - So all A's come next. They are never separated from each other (a clique, all adjacent to g), so they come in reverse σ-order.
   - By (F1), the reverse of O(y + 1/2) is O(y + 1/2 + k/2) = O(x − 1/2 + k) = O(x − 1/2). The position of g inside the σ-order of A's does not matter.

3. **B's.** g separates every B from every C and every D, in favour of the B. Two B's are separated first by their A-neighbours, B\_j ↔ A\_{j+1}. Later vertices of B ∪ C are adjacent to all of B and so never separate two B's. So B\_j is ranked by the position of A\_{j+1}, which is by δ\_{x−1/2}(j+1) = δ\_{x−3/2}(j). That is O((x − 1/2) − 1).

4. **C's before D's.** C\_l has the A-neighbour A\_{l+1}, while D's have no A-neighbour, so the C comes first. The C's are ordered by A\_{l+1}, just like the B's, giving O(x − 3/2).

5. **D's last.** D\_i is separated from D\_j first by its B-neighbour B\_i, since D's have no A-neighbours and the B's come before the C's. So the D's follow the B-order, O(x − 3/2).

The result is S(x − 1/2). ∎

## 5. Cocomparability, distinctness and the period

**Cocomparability.** Every ordering of the form f, g, A, B, C, D (with any order inside each class) is umbrella-free. Take a <\_σ b <\_σ c with ac an edge; then ab or bc is an edge. Check each edge type:
- fg: no vertex lies between f and g.
- g–A, g–B: everything between is in A ∪ B, which is adjacent to g.
- A–A, B–B, C–C, D–D: a clique.
- A\_i–B\_{i−1}: a middle A is adjacent to A\_i, and a middle B is adjacent to B\_{i−1}.
- A\_i–C\_{i−1}: a middle A is adjacent to A\_i, and a middle B or C is adjacent to C\_{i−1}.
- B–C: everything between is in B ∪ C.
- B\_i–D\_i: a middle B or C is adjacent to B\_i, and a middle D is adjacent to D\_i.
- C–D: a middle C is adjacent to the C, and a middle D is adjacent to the D.

So G\_k is a cocomparability graph for every k, and each S(x) is a cocomparability ordering.

**Distinctness.** In S(x), the first two A's are v\_0, v\_1 of O(x). They are adjacent integers at distances 1/4 and 3/4 from x, so x = v\_0 + (v\_1 − v\_0)/4 is determined mod k. The 2k values x ∈ 1/4 + (1/2)Z (mod k) give 2k distinct orderings S(x). Each S(x) starts with f and each R(x) starts with a D, so no S equals an R.

**Period.** Start the sweeps at σ\_0 = S(x\_0). By Claims 1 and 2, σ\_{2t} = S(x\_0 − t/2) and σ\_{2t+1} = R(x\_0 − t/2).
- A period P must be even, because of the first vertex.
- With P even, S(x\_0 − P/4) = S(x\_0) forces P/4 ≡ 0 mod k.
- So the least period is exactly 4k, and the sweep map has a cycle of length 4k through cocomparability orderings.

Hence LexCycle(G\_k) ≥ 4k. ∎
