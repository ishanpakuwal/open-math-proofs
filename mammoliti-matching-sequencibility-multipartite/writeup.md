# Matching sequencibility of complete multipartite graphs of even order

**AI-assisted proof (Claude)**

**Status.** Even sn: proved, Lean complete. Odd sn: open.

## The question

A. Mammoliti, *The r-matching sequencibility of complete multi-k-partite k-graphs*, [arXiv:1905.03953](https://arxiv.org/abs/1905.03953) (2019), ends with:

> **Conjecture 7.1.** For any integers n ≥ 2 and s ≥ 2, ms(K\_{s(n)}) = cms(K\_{s(n)}) = ⌊sn/2⌋ − 1.

Here K\_{s(n)} is the complete s-partite graph with s parts of size n. ms(G) is the largest m such that the edges of G can be ordered so that every m consecutive edges form a matching; cms(G) is the same for cyclic orders (Alspach; Brualdi–Kiernan–Meyer–Schroeder). The case s = 2 (K\_{n,n}) is a theorem of Brualdi et al.

## Result

**Theorem.** If sn is even (s ≥ 2, n ≥ 1, sn ≥ 4), then ms(K\_{s(n)}) = cms(K\_{s(n)}) = sn/2 − 1.

So Conjecture 7.1 holds whenever sn is even. The cases n = 1 (complete graphs of even order, Alspach) and s = 2 (Brualdi et al.) were known, so the new part is s ≥ 3, n ≥ 2 with sn even. The odd case (s and n both odd) stays open.

## Proof

Throughout, N = sn is even, k = N/2, m = k − 1 and d = (s−1)n.

**Upper bound.** Since cms ≤ ms, it is enough to show ms ≤ k − 1. Suppose every k consecutive edges form a matching. Then every window is a perfect matching. The windows {e\_i, …, e\_{i+k−1}} and {e\_{i+1}, …, e\_{i+k}} share k−1 edges, so e\_{i+k} covers exactly the two vertices of e\_i, that is, e\_{i+k} = e\_i. This is impossible, since |E| > k.

**Lower bound.** Vertices: Z\_d ∪ {∞\_0, …, ∞\_{n−1}}. Parts: the residue classes of Z\_d mod (s−1), each of size n, together with {∞\_a}. Then σ: x ↦ x+1 on Z\_d (fixing every ∞\_a) is an automorphism. An edge {x, y} of Z\_d joins different parts iff its difference D = y − x is not a multiple of s−1. Its σ-orbit has size d, unless D = d/2; in that case d is even, and d/2 = (s−1)·n/2 if n is even, while if n is odd then s is even and d = (s−1)n is odd, so this case does not occur. So d/2 is never a between-part difference. Each ∞\_a-orbit {∞\_a x} has size d.

*Step 1: the difference set.* Write each D ∈ {1, …, d−1} with (s−1) ∤ D as D = j(s−1) + i, 0 ≤ j < n, 1 ≤ i ≤ s−2. Reflection D ↦ d − D sends (j, i) to (n−1−j, s−1−i). Define S:
- s even: D ∈ S iff i is odd. (s−1 is odd, so i and s−1−i have opposite parity.)
- s odd (then n is even): for j < n/2, D ∈ S iff i is odd; for j ≥ n/2, D ∈ S iff i is even. (Here j < n/2 iff n−1−j ≥ n/2, and s−1−i has the parity of i.)

Then (a) S has no multiple of s−1; (b) S has exactly one of D, d−D for each non-multiple D; (c) S has no two consecutive integers. For (c): inside a run of fixed j, membership alternates with i, and different runs are separated by multiples of s−1. Then |S| = (d − n)/2, since there are d − 1 − (n − 1) non-multiples in {1, …, d−1}.

*Step 2: the starter.* Set r = −1, l = 0, a = 0. While r + l < d − 1: set r ← r + 1. If r + l + 1 ∈ S, set l ← l + 1 and take the edge (r, −l); otherwise take the edge (r, ∞\_a) and set a ← a + 1.

The value w = r + l starts at −1. It rises by 2 on a pair step (landing on an element of S) and by 1 on an ∞ step (and then w + 1 ∉ S). A value v − 1 with v ∈ S is never reached: it would come either from v − 2 by an ∞ step, but that step needs v ∉ S, or from v − 3 by a pair step, but that needs v − 1 ∈ S, against (c). Since w moves in steps of 1 or 2, every v ∈ S (v ≤ d − 1) is reached from v − 2 by a pair step. So the pair edges have differences r + l running over S, once each. The loop ends at w = d − 1 exactly (w = d would need d ∈ S). The finite vertices used are 0, …, r and −1, …, −l with r + l = d − 1, so all of Z\_d is used once. The number of ∞ edges is d − 2|S| = n. So F\_0 is a perfect matching with k edges. By (a) and (b), and since d/2 is never a between-part difference, F\_0, σF\_0, …, σ^{d−1}F\_0 partition the edge set.

*Step 3: the window lemma.* Order the edges cyclically as F\_0, σF\_0, …, σ^{d−1}F\_0, each block in the transported order e\_1, …, e\_k. A window of k − 1 consecutive edges meets at most two consecutive blocks. It is a matching iff, for all p < q with q ≥ p + 2, σ(e\_p) and e\_q are disjoint. Applying σ^t covers every pair of consecutive blocks, including the wrap, since σ^d = id. In words: **σ(e\_p) meets F\_0 only in positions ≤ p + 1.**

In step p the right vertex is p − 1 (r goes up by one at every step). Its shift p is the right vertex of step p + 1 for p < k. At the last step, r + 1 = d − l ≡ −l is the last left vertex, used at a position ≤ k. A left vertex −l shifts to −(l−1), which was used at an earlier step, or to 0 (position 1) if l = 1. Each ∞\_a is fixed and used only in e\_p itself. So the condition holds, and cms(K\_{s(n)}) ≥ k − 1. A cyclic order gives a linear one, so ms ≥ cms ≥ k − 1. ∎

(The case s = 2 gives S = ∅, all edges to ∞, i.e. a starter for K\_{n,n}: Brualdi et al.'s theorem again.)

**Examples.** K\_{3(4)}: d = 8, S = {1, 3}, starter (0, 7), (1, 6), ∞\_0–2, ∞\_1–3, ∞\_2–4, ∞\_3–5. K\_{4(3)}: d = 9, S = {1, 4, 7}, starter (0, 8), ∞\_0–1, (2, 7), ∞\_1–3, (4, 6), ∞\_2–5.

## Lean

Folder lean/ is a Lake project (Lean 4.36.0, Mathlib v4.36.0; 8 files in MQ/, about 1,100 lines). `lake build`, then `lake env lean Check.lean`. The headline is

```
theorem MQ.mammoliti_even (s n : ℕ) (hs : 2 ≤ s) (hn : 1 ≤ n) (heven : Even (s * n)) (h4 : 4 ≤ s * n) :
    ms (completeEquipartiteGraph s n) = s * n / 2 - 1 ∧
    cms (completeEquipartiteGraph s n) = s * n / 2 - 1
```

It uses only the standard axioms (propext, Classical.choice, Quot.sound) and no native\_decide. The graph is Mathlib's `completeEquipartiteGraph s n` (vertices Fin s × Fin n, adjacent iff in different parts). MQ/Defs.lean defines ms and cms from the paper's wording: an order is a duplicate-free list of all the edges, `LinValid m L` says any two edges less than m apart in L are disjoint, `CycValid m L` says the same with cyclic distance, and ms, cms are the suprema of the valid m.

Files: Upper (a window that is a perfect matching forces a repeat), Walk (the walk w = r + l and its facts), Model (vertices Z\_d ∪ {∞\_a} encoded in Fin s × Fin n), Core (the starter is a matching; the window lemma), Order (the cyclic order is valid, wrap included), Full (every listed edge is an edge, every edge is listed; no repeats by counting edges with the degree sum), Final (the set S of Step 1, with (a), (b), (c) and |S| = (d − n)/2, and the theorem).

## Computations

- scripts/check.py, `starter_gen2(s, n)`, builds the starter, then the full cyclic order. It checks that the edges are exactly those of K\_{s(n)}, each once, and that every window of k − 1 consecutive edges is a matching. It also checks (a)-(c) for S. All 289 cases with 2 ≤ s ≤ 20, 1 ≤ n ≤ 20 and sn even pass. An independent implementation checked 146 cases (s ≤ 15, n ≤ 14).
- scripts/ms.c: exhaustive search over edge orders. It confirms ms(K\_{3(3)}) = cms(K\_{3(3)}) = 3: for odd sn the conjectured value ⌊sn/2⌋ − 1 is attained and one more is impossible in this case.
- scripts/st.c and starters\_found.txt: the computer search for starters that led here.

## Odd sn (open)

For s, n odd (n ≥ 3), the conjecture says ms = cms = (sn−3)/2. What we know: with d = (s−1)n and m = (sn−1)/2, E = dm + d/2. So in any set of d disjoint consecutive windows of m edges, each vertex is missed at most once. Also e\_{i+m} = {a\_i, u\_i}, where e\_i = {a\_i, b\_i}, u\_i is the vertex missed by window i, and u\_{i+1} = b\_i.

Computed (scripts/odd\_cyclic\_tokens.c): in a cyclic order of a d-regular graph on N = 2m+1 vertices in which every m consecutive edges form a matching, every vertex has d/2 gaps of length m and d/2 of length m+1 between its appearances, and at each position one endpoint has the short gap and the other the long one. A search over all such structures finds none without a repeated edge for 4 ≤ d ≤ 2m, m ≤ 6 (d = 2 gives a cycle). So the cyclic upper bound for odd sn looks like a general fact about regular graphs of degree at least 4 (Brualdi et al. proved it for complete graphs), not proved here. The linear upper bound must use the parts: for n = 1 (complete graphs of odd order) ms = m is attained (Alspach).

## Earlier claims

No earlier proof found. OpenAlex: the paper has no citers. Mammoliti's other papers: Horsley–Mammoliti, *The cyclic matching sequenceability of regular graphs* (JGT 2021), is about minimum values over regular graphs (abstract). Kreher–Pastine–Tollefson, *A note on the cyclic matching sequencibility of graphs* (Australas. J. Combin. 61, 2015), answers Brualdi et al.'s three questions on ms versus cms with a graph family Y\_n (abstract); no overlap. Also searched: GitHub issues and README searches (id, "matching sequencibility", author), preprint indexes, and other public collections of results. GitHub code searches for the arXiv id, "matching sequencibility" and the author found nothing relevant.
