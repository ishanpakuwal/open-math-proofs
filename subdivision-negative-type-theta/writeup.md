# Subdivided graphs with a theta never have negative type

**AI-assisted proof (Claude)**

## The question

Campbell, Hendrey, Lund and Tompkins, *Metric graphs of negative type*, arXiv:2501.07098 (January 2025), show that a metric graph has negative type exactly when it contains no theta. For ordinary graphs they deduce that the shortest-path metric of the 180-subdivision of any graph with a $`K_{2,3}`$ minor is not of negative type (their Corollary 7), and that the 2-subdivision of $`K_4`$ is $`\ell_1`$-embeddable (their Proposition 8). They then propose:

> **Conjecture 9.** There is no graph $`G`$ with a $`K_{2,3}`$ minor where the shortest distance metric of the 3-subdivision of $`G`$ has negative type.

Here the $`k`$-subdivision $`G^{(k)}`$ replaces every edge by a path with $`k`$ new internal vertices (length $`k+1`$); this is the paper's convention (the 180-subdivision has segments of length 181). A finite metric space $`(X,d)`$ has negative type if $`\sum_{x,y}\omega(x)\omega(y)d(x,y)\le 0`$ for every $`\omega:X\to\mathbb R`$ with $`\sum_x\omega(x)=0`$.

## Result

**Lean status.** Conjecture 9 itself (k = 3) is complete in Lean. The theorem for odd k ≥ 5 and Corollary 2 are proved by hand only.

A *theta* in a graph is a pair of distinct vertices $`u,v`$ with three $`u`$–$`v`$ paths that pairwise share only $`u`$ and $`v`$.

**Theorem.** Let $`k\ge 3`$ be odd and let $`G`$ be a connected graph that contains a theta. Then the shortest-path metric $`d`$ of $`G^{(k)}`$ is not of negative type. More precisely, there are vertices $`x_i,y_i,z_i,x_{i+1},y_{i+1},z_{i+1}`$ of $`G^{(k)}`$ such that, with $`B=(x_i,y_i,z_i)`$ and $`R=(x_{i+1},y_{i+1},z_{i+1})`$,
$$\sum_{\{p,q\}\subset B}d(p,q)+\sum_{\{p,q\}\subset R}d(p,q)-\sum_{p\in B,\,q\in R}d(p,q)\ \ge\ 1 ,$$
so $`\omega=\sum_{p\in B}\delta_p-\sum_{q\in R}\delta_q`$ has $`\sum\omega=0`$ and $`\sum_{p,q}\omega(p)\omega(q)d(p,q)\ge 2`$.

**Corollary 1 (Conjecture 9).** If $`G`$ has a $`K_{2,3}`$ minor, the 3-subdivision of $`G`$ does not have negative type. (Since $`K_{2,3}`$ has maximum degree 3, a $`K_{2,3}`$ minor gives a subdivision of $`K_{2,3}`$, which is a theta. If $`G`$ is disconnected, apply the theorem to the component holding the minor; the metric of $`G^{(3)}`$ restricted to that component is the component's own metric.)

The theorem is stronger than the conjecture: $`K_4`$ and the diamond $`K_4-e`$ have no $`K_{2,3}`$ minor, but they contain thetas, so their 3-subdivisions are not of negative type either.

**Corollary 2 (characterization).** For odd $`k\ge3`$ and connected $`G`$: $`G^{(k)}`$ has negative type if and only if $`G`$ contains no theta, that is, every block of $`G`$ is an edge or a cycle.

*Proof of the converse direction.* A theta in $`G^{(k)}`$ has branch vertices of degree at least 3, which are original vertices, and each of its paths runs through whole subdivided edges, so it comes from a theta in $`G`$. Hence if $`G`$ has no theta, $`G^{(k)}`$ has none, so it has no subdivision of $`K_{2,3}`$ and therefore no $`K_{2,3}`$ minor. By Gupta–Newman–Rabinovich–Sinclair (Combinatorica 24, 2004; quoted as Theorem 2 in the source paper) its shortest-path metric embeds in $`\ell_1`$, so it has negative type. ∎

For $`k\in\{1,2\}`$ the answer depends on more than thetas: the 1- and 2-subdivisions of $`K_4`$ have negative type (the second is the paper's Proposition 8), while the 1-subdivision of the diamond does not (it contains a subdivided $`K_{2,3}`$ as the whole graph).

## Proof of the theorem

Write $`H=G^{(k)}`$, $`m=k+1`$ (even, at least 4) and $`d=d_H`$. Vertices of $`H`$ coming from $`V(G)`$ are *original*; the others are *subdivision vertices* and have degree 2. Every vertex of degree at least 3 is original, and every path in $`H`$ between original vertices runs through whole subdivided edges, so its length is a multiple of $`m`$.

**Step 0 (a minimal theta).** A theta in $`G`$ gives one in $`H`$. Let $`T`$ be a theta in $`H`$ of minimum total length $`|P_1|+|P_2|+|P_3|`$, with branch vertices $`u,v`$ and paths ordered $`|P_1|\le|P_2|\le|P_3|`$. The branch vertices have degree at least 3, so they are original, and each $`|P_j|`$ is a positive multiple of $`m`$. For a vertex $`w`$ of $`P_j`$ write $`\mathrm{pos}_j(w)`$ for its distance from $`u`$ along $`P_j`$, and let $`d_T`$ be the path metric of the subgraph $`T`$.

**Lemma 1 (shortcuts are long).** Let $`S`$ be a path of length at least 1 in $`H`$ with ends $`a,b\in T`$ and no inner vertex in $`T`$.
(a) If $`a,b`$ lie on a common path $`P_j`$, then $`|S|\ge d_{P_j}(a,b)\ge d_T(a,b)`$.
(b) If $`a`$ is an inner vertex of $`P_i`$ and $`b`$ an inner vertex of $`P_j`$ with $`i\ne j`$, then $`|S|\ge\mathrm{pos}_j(b)\ge d_T(u,b)`$.

*Proof.* (a) Replacing the part of $`P_j`$ between $`a`$ and $`b`$ by $`S`$ gives a theta of length $`|T|-d_{P_j}(a,b)+|S|`$, so minimality gives the claim.
(b) Let $`k`$ be the third index. Remove from $`T`$ the inner vertices and the edges of $`P_i[u,a]`$ (the part of $`P_i`$ from $`u`$ to $`a`$) and add $`S`$. Then $`b`$ and $`v`$ are joined by three internally disjoint paths: $`P_j[b\to v]`$; $`S`$ from $`b`$ to $`a`$ followed by $`P_i[a\to v]`$; and $`P_j[b\to u]`$ followed by $`P_k[u\to v]`$. This theta has length $`|T|-\mathrm{pos}_i(a)+|S|`$, so $`|S|\ge\mathrm{pos}_i(a)`$. Exchanging the roles of $`a`$ and $`b`$ (remove $`P_j[u,b]`$ instead; the new theta has branch vertices $`a`$ and $`v`$) gives $`|S|\ge\mathrm{pos}_j(b)\ge d_T(u,b)`$. ∎

**Lemma 2 (exact distances from near $`u`$).** Let $`x`$ be the vertex of $`P_1`$ with $`\mathrm{pos}_1(x)=s\in\{0,1,2\}`$. Then $`d(x,y)=d_T(x,y)`$ for every vertex $`y`$ of $`T`$.

*Proof.* Clearly $`d\le d_T`$. Suppose some $`y\in T`$ has $`d(x,y)<d_T(x,y)`$, take a shortest $`x`$–$`y`$ path $`Q`$ in $`H`$, let $`y'`$ be the first vertex of $`Q`$ in $`T`$ with $`d(x,y')<d_T(x,y')`$, and let $`z`$ be the last vertex of $`T`$ on $`Q`$ before $`y'`$. The subpath $`S`$ of $`Q`$ from $`z`$ to $`y'`$ has no inner vertex in $`T`$, $`d(x,z)=d_T(x,z)`$, and $`d(x,y')=d(x,z)+|S|`$, hence $`|S|<d_T(z,y')`$.
If $`z,y'`$ lie on a common $`P_j`$ (this includes $`z`$ or $`y'`$ in $`\{u,v\}`$), Lemma 1(a) contradicts this. Otherwise $`z,y'`$ are inner vertices of different paths. Then $`z`$ has a neighbour outside $`T`$ besides its two neighbours on its path, so $`z`$ is original and $`z\ne u`$. Every path in $`T`$ from $`x`$ to such a $`z`$ either passes through $`u`$ (length at least $`s`$) or runs forward along $`P_1`$ to an original vertex (length at least $`m-s\ge 4-2\ge s`$). So $`d_T(x,u)=s\le d_T(x,z)=d(x,z)`$, and by Lemma 1(b), $`d_T(u,y')\le|S|`$. Thus $`d_T(x,y')\le d_T(x,u)+d_T(u,y')\le d(x,z)+|S|=d(x,y')`$, a contradiction. ∎

**Step 3 (the witness).** Put $`c_2=(|P_1|+|P_2|)/2`$ and $`c_3=(|P_1|+|P_3|)/2`$; these are integers because each $`|P_j|`$ is a multiple of the even number $`m`$. For $`s=0,1,2`$ let $`x_s`$ be the vertex of $`P_1`$ at position $`s`$, $`y_s`$ the vertex of $`P_2`$ at position $`c_2-s`$, and $`z_s`$ the vertex of $`P_3`$ at position $`c_3-s`$ (valid since $`|P_1|\le c_2\le|P_2|`$ and $`c_2-2\ge m-2>0`$, and likewise for $`c_3`$).

*Cross distances.* For $`p\in P_1`$, $`q\in P_2`$, a route through $`P_3`$ is never shorter than one through $`u`$ or $`v`$ inside $`P_1\cup P_2`$ (because $`|P_3|\ge|P_1|`$), so $`d_T(x_s,y_t)=\min(c_2+s-t,\ c_2-s+t)=c_2-|s-t|`$, and by Lemma 2 $`d(x_s,y_t)=c_2-|s-t|`$. Likewise $`d(x_s,z_t)=c_3-|s-t|`$. Hence for $`i\in\{0,1\}`$:
$$d(x_i,y_i)+d(x_{i+1},y_{i+1})+d(x_i,z_i)+d(x_{i+1},z_{i+1}) = d(x_i,y_{i+1})+d(x_{i+1},y_i)+d(x_i,z_{i+1})+d(x_{i+1},z_i)+4. \tag{1}$$

*The middle points have degree 2.* $`c_2\equiv 0`$ or $`m/2 \pmod m`$, so $`c_2-1\not\equiv0\pmod m`$ (as $`m\ge4`$): $`y_1`$ is a subdivision vertex, of degree 2, with neighbours $`y_0,y_2`$. The same holds for $`z_1`$ with neighbours $`z_0,z_2`$.

*Disjointness.* All $`y_t,z_t`$ have positive position, so none is $`u`$. $`P_2\cap P_3=\{u,v\}`$, and $`y_0=v`$ only if $`|P_1|=|P_2|`$, $`z_0=v`$ only if $`|P_1|=|P_3|`$; all other $`y_t,z_t`$ are inner vertices. So the only possible coincidence among the $`y`$'s and $`z`$'s is $`y_0=z_0=v`$; in particular $`y_1\ne z_1`$ and they are not adjacent.

*Inequality between the $`y`$'s and $`z`$'s.* Since $`y_1\ne z_1`$ has degree 2, $`d(y_1,z_1)=1+\min_{a\in\{0,2\}}d(y_a,z_1)`$, and since $`y_a\ne z_1`$ and $`z_1`$ has degree 2, $`d(y_a,z_1)=1+\min_{b\in\{0,2\}}d(y_a,z_b)`$. So $`d(y_1,z_1)=2+d(y_a,z_b)`$ for some $`a,b\in\{0,2\}`$, and with the triangle inequality:
- $`(a,b)=(0,0)`$: $`d(y_0,z_0)+d(y_1,z_1)=(1+d(y_0,z_0))+(1+d(y_0,z_0))\ge d(y_1,z_0)+d(y_0,z_1)`$;
- $`(a,b)=(0,2)`$: $`d(y_0,z_0)+d(y_1,z_1)=(1+d(y_0,z_0))+(1+d(y_0,z_2))\ge d(y_1,z_0)+d(y_0,z_1)`$;
- $`(a,b)=(2,0)`$: $`d(y_0,z_0)+d(y_1,z_1)=(1+d(y_0,z_0))+(1+d(y_2,z_0))\ge d(y_0,z_1)+d(y_1,z_0)`$;
- $`(a,b)=(2,2)`$: symmetric to the first case with indices $`1,2`$.

So for some $`i\in\{0,1\}`$,
$$d(y_i,z_i)+d(y_{i+1},z_{i+1})\ge d(y_i,z_{i+1})+d(y_{i+1},z_i). \tag{2}$$

*Conclusion.* Adding (1) and (2) for this $`i`$, the left side is $`\sum_{B}d+\sum_{R}d`$ (the three pairs inside $`B`$ and the three inside $`R`$), and the right side is the sum of the six cross pairs other than $`(x_i,x_{i+1}),(y_i,y_{i+1}),(z_i,z_{i+1})`$, plus 4. Those three pairs are edges of $`H`$, of distance 1 each. Hence $`\sum_B d+\sum_R d-\sum_{B\times R}d\ge 4-3=1`$. If $`y_0=z_0=v`$ and $`i=0`$, $`B`$ is a multiset with $`v`$ twice; the computation is unchanged. ∎

## Lean verification

`lean/SubdivisionNegType.lean` (1,378 lines, sha256 `ffa22034…`, Lean 4.36 with Mathlib, standard axioms only, no `sorry`, no `native_decide`, about 15 s) proves Conjecture 9 in full:

```lean
theorem conjecture9 {W : Type*} [Fintype W] [DecidableEq W] [LinearOrder W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hG : G.Connected) (hK : MinorT.HasK23Minor G) :
    ¬ SubdivNT.NegType (Sub3.sub3 G)
```

- `NegType H`: for every `ω : V → ℝ` with `∑ ω = 0`, `∑ₓ ∑ᵧ ω x ω y · dist x y ≤ 0` (Mathlib's `SimpleGraph.dist`).
- `Sub3.sub3 G`: the 3-subdivision, with vertex type `W ⊕ {(a, b, i) : a < b, ab ∈ E(G), i : Fin 3}`; the linear order on `W` only orients each edge once.
- `HasK23Minor G`: disjoint branch sets `B 0, B 1, C 0, C 1, C 2`, each inducing a connected subgraph, with an edge between every `B i` and every `C j`.
- `G` is assumed connected, so that the shortest-path distance is a metric.

The file has three parts. `SubdivNT.not_negType` is the abstract theorem: in a connected graph with a vertex set `O` containing every vertex of degree at least 3, such that every path between vertices of `O` has length divisible by an even `m ≥ 4`, a theta with branch vertices in `O` rules out negative type (minimal theta, Lemmas 1 and 2, the six-point witness). `Sub3.not_negType_of_theta` checks the two properties for the 3-subdivision (`m = 4`) and lifts a theta of `G` (no two of its paths single edges, which holds for any theta in a simple graph). `MinorT.theta_of_minor` turns a `K_{2,3}` minor into a theta (shortest paths inside the branch sets, and a tripod in each of `B 0`, `B 1`).

Not in Lean: the theorem for odd `k ≥ 5` beyond the abstract statement (the concrete `k`-subdivision is formalised only for `k = 3`), and Corollary 2 (the converse via Gupta–Newman–Rabinovich–Sinclair).

## Checks (computed, not part of the proof)

- `subdivision_gap.py`, `complete_graphs.py`: the largest eigenvalue of $`PDP`$ ($`P`$ the projection onto sum-zero vectors) for $`G^{(k)}`$, $`k=0,\dots,5`$: positive (not negative type) at $`k=3`$ for $`K_4,\dots,K_{10}`$, $`K_{2,3}`$, $`K_{2,5}`$, $`K_{2,8}`$, $`K_{3,3}`$, $`K_{4,4}`$, Petersen, prism, cube, wheel $`W_5`$ and the diamond; zero (negative type) for $`K_4`$ at $`k\le2`$ and for a cactus at every $`k`$.
- `check_witness.py`, `check_witness_sparse.py`: on 570 random connected graphs (dense, sparse, cubic, tree plus a few edges) containing a theta, the minimal theta of $`G^{(3)}`$ was found by min-cost flow and the six-point witness above was evaluated with exact distances of $`G^{(3)}`$: the value was at least 1 every time.
- `check_witness_other_k.py`: the same witness for $`k=5`$ gives at least 1; for even $`k`$ ($`4`$, $`6`$) it can give $`-1`$, so the theorem is stated for odd $`k`$. The eigenvalue check still finds $`G^{(k)}`$ not of negative type for even $`k\ge3`$ on every graph tried; a proof for even $`k`$ is not attempted here.

## Earlier work and search

- Source: arXiv:2501.07098v2 (Campbell, Hendrey, Lund, Tompkins), Conjecture 9. The proof above is the paper's proof of its Theorem 3 (minimal theta, their Lemmas 10 and 11, three points near $`u`$ and their antipodes) carried out on vertices of the subdivided graph, where the parity of $`m=k+1`$ makes all antipodes vertices and the middle antipodes subdivision vertices.
- Citing works (OpenAlex, December 2026): Liu–Xu, *Strong negative type of star-shaped manifolds* (arXiv:2610.20023), and Z. Xu, *Negative type and circle attachments in geodesic spaces of finite length* (Zenodo 24370190, abstract read via DataCite: distance estimates and cactus approximation for metric graphs with small negative-type defect). Neither treats subdivisions or Conjecture 9.
- GitHub (issues, code and README search by arXiv id, author names, "negative type" with subdivision/theta/K2,3), Left to Solve's statement files, the blakestone-x/math tree, indexes of AI-written preprints and results, DataCite (negative type with subdivision/theta/K2,3, 2025 on): no claim found. Two hits only cite the paper (tavisrudd/init-working-notes, a chapter on connection probabilities; RSS mirrors).
