# Subcubic spanning trees with prescribed odd vertices: an Ore-type condition suffices

**AI-assisted proof (Claude)**

**Source.** T. Wang and B. Wu, *Subcubic spanning trees with a prescribed set of odd-degree vertices*, arXiv:2612.41223 (24 Dec 2026), Question 4.2. "[WW]" below is this paper.

**Status.** Proved below by hand, using Sections 2 and 3 of [WW] (Lemmas 2.1–2.3, Proposition 2.4, Section 3 and the resulting Theorem 1.2). I re-read and checked these parts, but [WW] is itself an unreviewed preprint. A separate AI referee pass rechecked every step below and found it correct. Computer checks are listed at the end; they support the proof but are not part of it.

## Theorem
Let G have order n ≥ 2 and let d(x) + d(y) ≥ n + 1 for all distinct **nonadjacent** x, y. Then for every nonempty S ⊆ V(G) of even size, G has a spanning tree T with d_T(v) ∈ {1, 3} for v ∈ S and d_T(v) = 2 for v ∉ S.

[WW] prove this when the inequality also holds for all pairs inside S (their Theorem 1.2), and ask whether that extra assumption can be dropped. It can.

## Conventions
W = V∖S, s = |S|, w = |W|, n = s + w. A tree U ⊆ G is **admissible** if it has at least two vertices, contains W, and has degree 2 at vertices of W and degree 1 or 3 at the vertices of S it contains. R = V∖V(U) ⊆ S is its omitted set and r = |R|, which is even. d_X(v) counts neighbours of v in X. For z ∈ R let b(z) = Σ (2 − d_U(v)) over the neighbours v of z in U; so b(z) is at most the number of leaves of U adjacent to z.

An edge yz with y, z ∈ S is **bad** if d(y) + d(z) ≤ n. Call a vertex low if its degree is at most n/2. Two low vertices are adjacent, and every bad edge has a low end. Let Q be the set of low vertices in S. **Q is a clique.**

**Insertion lemma** ([WW, Lemma 2.1], with the order and degree-sum bound as parameters). Let H be a graph of order N in which nonadjacent pairs have degree sum at least N + ε. Let U be a tree in H, p ∈ V(U), z ∈ R = V(H)∖V(U), r = |R|. If pz is an edge, or d_R(p) + d_R(z) + b(z) ≤ r + ε, then there is a tree on V(U) ∪ {z} in which z is a leaf, p has one more edge, and all other degrees are unchanged.
*Proof.* If p ≁ z, root U at p. If a parent v and child u satisfy v ~ z and u ~ p, replace vu by pu and vz. Otherwise N(p) ∩ V(U) is disjoint from the children of N(z) ∩ V(U), and neither contains p. So d(p) − d_R(p) + d(z) − d_R(z) − b(z) ≤ N − r − 1, giving d_R(p) + d_R(z) + b(z) ≥ r + 1 + ε. ∎
We use it with H = G, ε = 1, and with H = G − x, ε = 0 (deleting x lowers a degree sum by at most 2 and the order by 1).

## Step 1. It is enough to start without bad edges outside
**Lemma 1.** If G has an admissible tree T₀ with no bad edge in G[R], then G has the required spanning tree.

*Proof.* Section 3 of [WW] turns a nonspanning admissible tree into one that either (i) covers two more vertices, or (ii) covers equally many and has fewer edges in G[R]. Its only use of the degree condition on an adjacent pair is for the edge yz of G[R] in their Lemma 3.2, so it applies whenever G[R] has no bad edge. We must check that the new tree again has no bad edge outside.
- Extensions in their Lemmas 3.1–3.3 add two vertices of R; the new omitted set is a subset of R.
- The replacement in Lemma 3.2 puts z ∈ R in and takes out a vertex c with no neighbour in R. So c is isolated in the new omitted graph, whose edges are all old edges.
- In Proposition 3.4, R is independent, and one or two such replacements are followed by an extension. A replaced vertex c again has no neighbour in R, and in the double replacement both removed vertices are re-attached. The new omitted set is independent.

So the property persists, and (|R|, e(R)) decreases lexicographically until R = ∅. ∎

For s = 2 the theorem is Ore's theorem on Hamilton-connected graphs. If S contains no bad edge it is [WW, Theorem 1.2]. **From now on s ≥ 4 and S contains a bad edge.** Let z be a vertex of least degree in S. Then z ∈ Q.

**Lemma 2.** It is enough to find an admissible tree T such that one of these holds:
 (a) G[R] has no bad edge (T need not contain z); (b) T contains z as a leaf; (c) T contains z, and z has a leaf neighbour x in T, where x is a vertex of second-smallest degree in Q if |Q| ≥ 2, and any vertex of S if |Q| = 1.

*Proof.* (a) is Lemma 1. In (b) and (c): if |Q| = 1 then R ∩ Q = ∅ and there is no bad edge in G[R]. If |Q| ≥ 2, T has a leaf q ∈ Q whose degree is at most that of every vertex of R ∩ Q. While |R ∩ Q| ≥ 2, attach the two vertices of least degree in R ∩ Q to q as leaves (Q is a clique, and q gets degree 3), and let one of them be the new q. This ends with |R ∩ Q| ≤ 1. If R ∩ Q = {z\*} and z\*y is a bad edge with y ∈ R, then d(q) + d(y) ≤ d(z\*) + d(y) ≤ n, so q ~ y. Attach z\* and y to q. Now R ∩ Q = ∅. ∎

## Step 2. The case where G[W] has a Hamilton path, or W = ∅
We get (b). By [WW, Lemma 2.3] (whose proof uses the degree condition only on nonadjacent pairs) there is an admissible path T₀. It has two leaves, and r = s − 2 ≥ 2. If z ∈ T₀, then z is a leaf. Let z ∈ R.

*Some leaf a is adjacent to z.* If a has another neighbour y ∈ R, attach both. Otherwise attach z to a, and insert any y ∈ R∖{z} at a. The omitted set is now R∖{z}, of size r − 1; a has no neighbour in it, y has at most r − 2, and b(y) ≤ 2 (leaves: z and the other end). The sum is at most r, as needed.

*No leaf is adjacent to z.* Then b(z) ≤ 0.
- If no leaf has a neighbour in R, insert z at a leaf a (0 + (r−1) + 0 ≤ r + 1), then any other y ∈ R at a (0 + (r−2) + 1 ≤ r).
- Otherwise let a leaf a have a neighbour y ∈ R. If d_R(a) + d_R(z) ≤ r + 1, insert z at a and then attach y to a.
- Otherwise a and z have at least (r + 2) − (r − 1) = 3 common neighbours in R, so r ≥ 4. Attach two of them, y and y′, to a. Let R₂ be the new omitted set, |R₂| = r − 2, z ∈ R₂. If y or y′ has a neighbour y″ ∈ R₂∖{z}, attach z and y″ to it. Otherwise attach z to y and insert any y″ ∈ R₂∖{z} at y: the omitted set has size r − 3, y has no neighbour in it, y″ has at most r − 4, and b(y″) ≤ 2 since y″ ≁ y′. The sum is at most r − 2, as needed.

In every case z ends as a leaf.

## Step 3. Set-up for the remaining case
Now W ≠ ∅ and G[W] has no Hamilton path. Put **W′ = W ∪ {z}**. Let x be as in Lemma 2(c); x ~ z, because Q is a clique, or, if |Q| = 1, we choose x to be the other end of a bad edge at z. Put **S″ = S∖{z, x}** and σ = |S″| = s − 2, which is even and ≥ 2. If U is a tree in G − x that contains W′, has degree 2 on W′ and degree 1 or 3 on the vertices of S″ it uses, then U + zx is admissible and satisfies (c). Call such a U **good**.

Take a cover of G[W′] by the minimum number t of disjoint paths. For ends u, v of different paths, the usual exchange argument ([WW, Lemma 2.2]) gives

 d_{W′}(u) + d_{W′}(v) ≤ |W′| − t = w + 1 − t.  (1)

If u ≁ v (forced by minimality), then their numbers of neighbours in S∖{z} sum to at least n + 1 − (w + 1 − t) = s + t. With A(u) = N(u) ∩ S″,

 **|A(u)| + |A(v)| ≥ s + t − 2 = σ + t.** (2)

Hence, for t ≥ 2: |A(u)| ≥ t, |A(u) ∩ A(v)| ≥ t, and σ ≥ t.

**t = 1.** Let P be a Hamilton path of G[W′]. As G[W] has none, z is an interior vertex of P. Then P − z is a minimum cover of G[W] by two paths, and the ends u, v of P are ends of different paths of it. As in (2), now for W, |N(u) ∩ S| + |N(v) ∩ S| ≥ n + 1 − (w − 2) = s + 3. So each is at least 3. Removing z and x leaves |A(u)|, |A(v)| ≥ 1 with sum at least s − 1 ≥ 3. So u, v have distinct representatives in S″; attaching them to P gives a good tree.

**From now on t ≥ 2.** Give each path-end one *mark* (a one-vertex path gets two marks at its vertex). A mark is an edge still needed. We join marks to vertices of S″: a vertex receiving three marks from different components is a *connector*, and a vertex receiving one mark is a *leaf*. A merger of three components leaves at least 3 marks in the new component, so components always keep at least two marks until the leaves are attached.

**Merging.** After i mergers, if at least four components remain, take one marked end from each of four. Their sets A have total size at least 2(σ + t) > 2σ + 2i. A total in which each unused vertex is counted at most twice is at most 4i + 2(σ − i). So some unused vertex is adjacent to three of the ends, and another merger is possible. We reach 2 components (t even) or 3 components (t odd).

**Greedy leaves.** When every original path has been joined to something, remaining marks lie on different original paths. Process them in order of increasing |A|. By (2), all but the first have |A| ≥ (σ + t)/2.

## Step 4. t odd
Since σ is even, σ ≥ t + 1.

**4a. The last merger is possible.** There are (t−1)/2 connectors and (t+3)/2 remaining marks, t + 1 vertices in total. The first leaf can be chosen as t > (t−1)/2. Before any later choice at most t vertices are used, and |A| ≥ (σ+t)/2 > t. We get a good tree.

**4b. The last merger is not possible.** Put i = (t−3)/2, the number of connectors so far.
- *All sets are large.* If a marked end has |A| = t + e, the ends in the other two components have |A| ≥ σ − e, so the three have at least t − e common neighbours. Hence t − e ≤ i, and **every marked end has |A| ≥ (3t+3)/2**.
- *σ is large.* For marked ends from the three components, 3(σ+t)/2 ≤ 2σ + i, so σ ≥ 2t + 3. By parity **σ ≥ 2t + 4**.
- *Pairs.* We choose two pairs of marks that join the three components, using two marks of the middle one. Let B₁, B₂ be the common neighbourhoods in S″ of the pairs; |B_k| ≥ t. We choose distinct unused p₁, b₁ ∈ B₁ and p₂, b₂ ∈ B₂. For t ≥ 5 this is possible since t − i = (t+3)/2 ≥ 4. For t = 3 we have i = 0, and for ends a, b, c from the three paths the pairwise intersections have total size at least 3(σ+3)/2 − σ = (σ+9)/2 > 9, so one of them has at least 4 elements. Use it as B₁; the other pair uses the second mark of one of these two paths, and |B₂| ≥ 3. Choose p₂, b₂ first and then p₁, b₁.
- Join each pair to p_k. Attach leaves to the remaining (t+1)/2 marks, avoiding b₁, b₂. Before the last choice at most i + 4 + (t−1)/2 = t + 2 < (3t+3)/2 vertices are used or reserved, so this works.

Now we have a tree U in G − x with t + 1 vertices of S″, (t+1)/2 leaves, and omitted set R ⊆ S″ of size σ − t − 1 ≥ t + 3 containing b₁, b₂. The only defects are that p₁, p₂ have degree 2.
- *Stage 1.* R always denotes the current omitted set. As long as possible, for an uncorrected k: if p_k has a neighbour y ∈ R∖{b₁, b₂}, attach y to p_k. If b_k has a neighbour y ∈ R∖{b₁, b₂}, replace p_k by b_k in the tree and attach y to it. (Neither operation affects the tree neighbours of the other p.)
- *Stage 2.* For each k still uncorrected, p_k and b_k have no neighbours in R outside {b₁, b₂}. If p_k ~ b_k, attach b_k. Otherwise d_R(p_k), d_R(b_k) ≤ 1, and b(b_k) is at most the number of leaves. Insert b_k at p_k by the insertion lemma with ε = 0. This needs 2 + (number of leaves) ≤ |R|. At the first correction it reads 2 + (t+1)/2 ≤ t + 3; at the second, 2 + (t+3)/2 ≤ t + 2. Both hold for t ≥ 3.

The result is a good tree.

## Step 5. t even, σ ≥ t + 2
Let D be the set of j = (t−2)/2 connectors after merging to two components. Choose a marked end in each, u′ and v′, and let B = A(u′) ∩ A(v′), |B| ≥ t. There are t/2 + 1 other marks.

**5a. Every vertex of B∖D is isolated in G[S″∖D].** Choose p ∈ B∖D, join u′, v′ to p, and attach leaves greedily (first: t > t/2 used; later: at most t used and |A| ≥ (σ+t)/2 ≥ t + 1). This uses t + 1 vertices, so r = σ − t − 1 ≥ 1. Take any y ∈ R. Then d_R(p) = 0. All neighbours of y among the leaves and R lie in S″∖D. If y ∈ B there are none. If y ∉ B they lie outside B ∪ D ∪ {y}, so there are at most σ − t − 1 = r of them. The insertion lemma (ε = 0) corrects p, giving a good tree.

**5b. Some p ∈ B∖D has a neighbour x′ ∈ S″∖D.** Join u′, v′ to p and attach x′ to p. Then attach leaves greedily to the t/2 + 1 other marks; in total t + 2 vertices are needed, and j + 2 = t/2 + 1 are used at the start.

*(i) The first choice fails.* As |A| ≥ t, this forces t = 2. The marked end u has A(u) = {p, x′}, and by (2) both ends v, v′ of the other path are adjacent to all of S″. Here u, u′ are the ends of the first path (possibly the same vertex, which then has two marks), and |A(u′)| ≥ 2.
 - If A(u′) ≠ {p, x′}: join u and v′ to p, attach x′ to p, join u′ to a vertex of A(u′)∖{p, x′} and v to another vertex (σ ≥ 4).
 - If A(u′) = {p, x′} and p or x′, say p, has a neighbour y ∈ S″∖{p, x′}: join u, v′ to p, attach y to p, join u′ to x′ and v to a fourth vertex.
 - Otherwise join u, v′ to p, u′ to x′, v to some a. Then r = σ − 3 ≥ 1, p has no neighbour in R, and any y ∈ R is not adjacent to x′, so d_R(y) + b(y) ≤ (r − 1) + 1 = r. Insert y at p.

*(ii) A later choice fails.* Before the last choice t + 1 vertices are used, so (σ+t)/2 ≤ t + 1 and σ = t + 2; only the last mark u fails. Let r₀ be the unused vertex. Then A(u) = S″∖{r₀}. By the ordering and (2), which now says that ends of different paths together miss at most 2 vertices of S″, every other leaf mark misses exactly one vertex. If some leaf mark v is adjacent to r₀, give r₀ to v and v's old leaf to u; done. So **all leaf marks miss exactly r₀**, and any one of them, say v, may be taken as the unserved one: hand v's leaf to the mark that was unserved.
 Suppose some other mark e, joined to a connector c, has e ~ r₀. Delete ec. The part containing e contains a leaf mark u (follow the tree away from c; if the part contains p, the branch at p leading neither to x′ nor towards e ends in a leaf mark). Regard u as unserved, join u to c (c ≠ r₀) and e to r₀. This is a tree and all marks are served; done.
 So all marks miss r₀. There are at least two leaf marks, on different paths, so by (2) every mark misses *exactly* r₀. If r₀ has a neighbour q ∈ S″, rebuild with q joining two marks and r₀ attached to q; everything else is completely joined, so this works. If r₀ is isolated in G[S″], build with a connector p of degree 2 and no attached vertex, omitting only r₀. Then r = 1, d_R(p) = d_R(r₀) = b(r₀) = 0, and the insertion lemma corrects p.

In all cases we have a good tree.

## Step 6. t even, σ = t
Here s = t + 2 and |S∖{z}| = t + 1. By (1) the neighbours in S∖{z} of ends u, v of different paths number at least s + t = 2(t + 1) in total. Hence, **for every minimum cover of G[W′], every path-end is adjacent to all of S∖{z}**, and d_{W′}(u) + d_{W′}(v) ≥ n + 1 − 2(t+1) = w + 1 − t, so (1) is an equality. Equality in the exchange argument gives, for the path u = u₁, …, u_a containing u and an end v of another path,

 v ~ u_i if and only if u ≁ u_{i+1}  (1 ≤ i < a).  (3)

**α. In some minimum cover, a path-neighbour z′ of z has a neighbour q ∈ S∖{z}.** Delete the edge zz′. There are t + 1 components. The one ending at z has z as a leaf and exactly one mark, at an end of the original path (at z itself if z was an end). The other components have two marks each. All marks except possibly the one at z′ are at vertices complete to S∖{z}. The 2t + 1 marks are served by t/2 connectors and t/2 + 1 leaves, i.e. by all t + 1 vertices of S∖{z}; merge the one-mark component first, so that every component still has a mark when it is needed, and label the vertices so that z′ is joined to q. This is a spanning tree as required.

**β. In some minimum cover z is a path-end, and S∖{z} contains an edge pq.** Let z be a leaf, with one mark on its component (at the other end, or at z if the path is {z}). There are t components and 2t − 1 marks. Use p to join two marks with q attached, (t−2)/2 connectors, and t/2 leaves: t + 1 vertices in all. Again the one-mark component is merged first. This is again a spanning tree as required.

**γ. Neither α nor β.** Since path-ends are complete to S∖{z}, no path-neighbour of z is a path-end, in any minimum cover. Take a minimum cover, let z = u_i on P = u₁…u_a, and let v, v′ be the ends of another path P′.
- If i < a and v ≁ u_{i+1}, then i + 1 < a, and (3) gives u₁ ~ u_{i+2}. The path u_{i+1} u_i … u₁ u_{i+2} … u_a has u_{i+1} as an end and as a path-neighbour of z, a contradiction. So v and v′ are adjacent to u_{i+1}, and by symmetry to u_{i−1} if i > 1.
- So we can remove z from P and either insert P′ between u_{i−1} and u_{i+1}, or, if z is an end of P, join P′ to the neighbour of z. Together with {z} this is a minimum cover in which **{z} is a path**.

So z is adjacent to all of S∖{z}, which is independent because β fails. The other t − 1 paths cover W and have ends complete to S∖{z}. Join them with (t−2)/2 connectors and t/2 + 1 leaves. This is an admissible tree using t of the t + 1 vertices of S∖{z}, and the unused vertex x₀ can be chosen freely. Its omitted set is {z, x₀}. If some zx₀ is not bad, we have (a) of Lemma 2.

Otherwise d(y) ≤ n − d(z) for all y ∈ S∖{z}. Two such y are nonadjacent, so n + 1 ≤ 2(n − d(z)) and d(z) ≤ (n−1)/2.
- *t ≥ 4.* By the equality in this step, d(u) + d(v) = n + 1 for ends of different paths. Applying this to z and ends of two other paths gives d(z) = (n+1)/2, a contradiction.
- *t = 2.* This does not occur: {z} would be one path of a two-path cover of G[W′], so the other would be a Hamilton path of G[W], which was excluded in Step 3.

This completes the proof. ∎

## Computer checks (support only)
Programs: `check_theorem.cpp`, `check_claims.cpp`; results: `output.txt`. Graphs were generated with nauty's geng.
- **Theorem.** All graphs with 6 ≤ n ≤ 10 satisfying the degree condition and having a bad adjacent pair, and all even S containing one: no failure. For n = 10 this is 8,101 graphs and 1,145,936 pairs (G, S).
- **Intermediate claims.** All graphs with 6 ≤ n ≤ 9 satisfying the condition, all even S with s ≥ 4, and *every* z ∈ S (and every x ∈ S adjacent to z): existence of the tree in Step 2, of a good tree for t = 1 and for t ≥ 2 with σ ≥ t + 2, and of the spanning tree when σ = t. No failure.
- **The construction itself.** `check_construction.py` runs Steps 3 to 5 on random graphs (t = 2 to 7) and asserts each inequality used; for Case 5b (i) and (ii) it only confirms that the case is entered as described. `check_case4b.py` runs Case 4b on 86,179 random graphs with t = 3, 5, 7. No failure in either.

## What Lean has checked
Files in `lean/` (Lean 4.38.0-rc2 with Mathlib, no `sorry`, standard axioms only; see `lean_output.txt`).
- `Insertion.lean`, theorem `insertion`: the insertion lemma, in full.
- `Counting.lean`: |A(u) ∩ A(v)| ≥ t; the merging step with four or more components; and in Case 4b, that all sets are large, that σ ≥ 2t + 4, that some intersection has at least 4 elements when t = 3, the choice of p₁, b₁, p₂, b₂, and the size bookkeeping.

**Not checked in Lean:** the theorem as a whole. In particular, not Lemmas 1 and 2, Step 2, the path-cover bound (1), the assembly of the trees in Steps 3 to 5, Step 6, or the results quoted from [WW]. Those rest on the written proof and the tests above.

## Prior art (searched 25 Dec 2026)
The source paper is one day old. Web and GitHub searches found no answer to Question 4.2 at the time. The repository LyLyTM/oddtree-lab, written from the abstract, verifies the Ore condition by enumeration at n = 7 only and gives no proof.

**Claimed on the same day, some hours earlier.** [JuryBu/swarm_math](https://github.com/JuryBu/swarm_math/tree/main/results/348_wang_wu_2612_41223_subcubic_spanning_ore_q42) (commit dated 25 December 2026, 16:59 UTC) gives a written proof that the answer is yes for all n ≥ 2. [nogueira6767/math-results](https://github.com/nogueira6767/math-results/tree/main/odd-degree-spanning-trees) (commit dated 25 December 2026, 23:36 UTC) states the same and includes a Lean proof. The proof here was found on the evening of 25 December (UTC) and published on 26 December. [ZackaryLoevseth/prescribed-odd-vertices-lean](https://github.com/ZackaryLoevseth/prescribed-odd-vertices-lean) added another complete Lean proof later on 26 December. We read the statements, not the proofs, and did not compile the Lean files. The proof here was found separately.
