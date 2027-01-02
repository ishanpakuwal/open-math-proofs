# The equitable chromatic spectrum of the block graphs B\_l(n,k) is gap-free

**AI-assisted proof (Claude)**

## The question

Dybizbański, Furmańczyk and Mkrtchyan, *Vizing-Goldberg type bounds for the equitable chromatic number of block graphs*, [arXiv:2002.10151](https://arxiv.org/abs/2002.10151) (v2, April 2020), Section 3.1, define a family of block graphs:

- B\_1(n,k) is a clique of size n;
- B\_l(n,k), for l ≥ 2, is built from B\_{l−1}(n,k) by adding to each simplicial vertex k − 1 pendant cliques, each of size n.

Their Theorem 3.3 gives an equitable ω(G)-colouring (ω = n), and they ask:

> **Question 3.6.** Is it true that graph G, G = B\_l(n,k), is equitably k-colorable for every k ≥ ω(G)? In other words: Is the equitable chromatic spectrum gap-free for B\_l(n,k) graphs?

(In the question, the letter k is the number of colours, not the parameter of the graph. Below, t is the number of colours.)

A t-colouring is *equitable* if any two colour classes differ in size by at most 1.

## Answer

**Theorem.** For all n ≥ 2, k ≥ 2, l ≥ 1 and every t ≥ n, the graph B\_l(n,k) has an equitable proper t-colouring. So the answer to Question 3.6 is yes.

The paper's section heading restricts the class to k ≥ 3. The theorem also covers k = 2, where B\_l(n,2) is a chain of cliques; this case costs nothing extra.

Hajnal–Szemerédi already gives t ≥ Δ + 1 = k(n − 1) + 1, and the authors' Theorem 3.3 gives t = n. The new range is n < t ≤ k(n − 1), but the proof below treats every t ≥ n the same way.

## Proof

Call the vertices added at step h the *level-h* vertices. Level 1 is the first clique. Every level-h vertex with h < l is a cut vertex, and the simplicial vertices of B\_h(n,k) are exactly the level-h vertices. So at step h + 1, each level-h vertex v gets m := (k − 1)(n − 1) new neighbours, forming k − 1 new cliques, each made of v and n − 1 new vertices. Let P\_h be the number of level-h vertices: P\_1 = n and P\_{h+1} = m P\_h. Every P\_h is a positive multiple of n. The blocks are the cliques, so a colouring is proper exactly when every clique is rainbow.

We colour level by level and keep this invariant:

**(I\_h)** The colouring of B\_h(n,k) is proper and equitable. Also, for each colour j, the number p\_j of level-h vertices with colour j lies in {⌊P\_h/t⌋, ⌈P\_h/t⌉}.

**(I\_1):** colour the first clique with colours 1, …, n. Each class has size 0 or 1, and ⌈n/t⌉ = 1 because t ≥ n.

**Step.** Assume (I\_h). Write P = P\_h and D = mP, the number of new vertices. Let a\_j be the current class sizes, which lie in {α, α + 1}, with r\_a classes of size α + 1. We choose target sizes T\_j ∈ {τ, τ + 1} with Σ T\_j = Σ a\_j + D, and with r\_T classes of size τ + 1:

- if r\_T ≥ r\_a, the classes of size τ + 1 include every class with a\_j = α + 1;
- otherwise they all lie among those classes.

Then y\_j := T\_j − a\_j takes only the two values τ − α and τ − α + 1, or τ − α − 1 and τ − α. In the second case τ > α, because D > 0 and r\_T < r\_a. So y\_j ≥ 0, and the y\_j differ by at most 1 and sum to D. Hence

  y\_j ∈ {⌊D/t⌋, ⌈D/t⌉} for every j.

We need to give each level-h vertex v a multiset M\_v of m colours, all different from c(v), with every colour used at most k − 1 times in M\_v, and with colour j used y\_j times in total. Given such multisets, sort M\_v and put its i-th element into group i mod (k − 1). Each of the k − 1 groups then has exactly n − 1 elements. A colour occurs in at most k − 1 consecutive positions, so the colours inside a group are distinct, and none equals c(v). So each group, together with v, is a rainbow clique. All class sizes become T\_j, so the colouring stays equitable. The new level's class counts are y\_j ∈ {⌊P\_{h+1}/t⌋, ⌈P\_{h+1}/t⌉}, so (I\_{h+1}) holds.

**The multisets exist.** This is a transportation problem. Each vertex v supplies m units. Each colour j demands y\_j units. Arc (v, j) exists for j ≠ c(v) and has capacity k − 1. By the supply–demand (Gale) theorem, all demands can be met if and only if, for every set C of colours,

  Σ\_{j∈C} y\_j ≤ Σ\_v min(m, (k − 1)·|C ∖ {c(v)}|).   (★)

Let s = |C|.

- If s ≥ n, every term on the right equals m, because |C ∖ {c(v)}| ≥ n − 1. The right side is then mP = D ≥ Σ\_C y\_j.
- If s ≤ n − 1, then m = (k − 1)(n − 1) ≥ (k − 1)s, so the right side equals (k − 1)(sP − Σ\_{j∈C} p\_j). This is at least s(k − 1)(P − ⌈P/t⌉), by (I\_h). The left side is at most s⌈mP/t⌉. So it suffices that

  ⌈mP/t⌉ ≤ (k − 1)(P − ⌈P/t⌉).   (★★)

The right side of (★★) is an integer, so it suffices that mP/t ≤ (k − 1)(P − ⌈P/t⌉). Dividing by k − 1, this is P(t − n + 1)/t ≥ ⌈P/t⌉.

- **t = n:** n divides P, so both sides equal P/n.
- **t ≥ n + 1:** the left side is at least 2P/t. If P ≥ t, then ⌈P/t⌉ ≤ P/t + 1 ≤ 2P/t. If P < t, then ⌈P/t⌉ = 1, and P(t − n + 1) − t = (P − 1)(t − n + 1) − (n − 1) ≥ 2(n − 1) − (n − 1) > 0, because P ≥ n.

So (★) holds, the multisets exist, and the induction goes through. Taking h = l proves the theorem. ∎

Remarks.
- The proof gives a polynomial algorithm: one max-flow per level.
- At t = n every step is tight, and the colouring is the authors' strongly equitable one.

## Lean

Complete. `lean/` (Lean 4.36, Mathlib) proves `EQ.question_3_6 : EQ.Question36`, which depends only on the standard axioms (propext, Classical.choice, Quot.sound). There is no `sorry` and no `native_decide`. The proof is 681 lines in 6 files; `lake build`, then `lake env lean Check.lean` prints the axioms.

- `Defs.lean` defines B\_l(n,k) concretely. A level-h vertex is a root index in Fin n plus a word of length h over Fin (k−1) × Fin (n−1). Two vertices are adjacent when they are distinct and lie in a common block: the root clique, or {v} ∪ {v·(a,b) : b}. The statement is: for all n, k ≥ 2, l ≥ 1 and t ≥ n, there is a proper colouring of B\_l(n,k) in Fin t whose colour classes differ in size by at most 1.
- The transportation step (★) is proved with Hall's theorem from Mathlib. Each parent gets (t − 1)(k − 1) − m dummy demand units that may use any of its slots.
- In the formal proof, the class sizes after each level are ⌊(N + j)/t⌋, where N is the number of vertices so far. This is the same as colouring the vertices cyclically, and it fixes the targets T\_j.

## Checks (in this folder)

- `scripts/construct.py` runs the construction above: a max-flow per level, then the round-robin split. It checks properness and equitability for all 2 ≤ n ≤ 5, 2 ≤ k ≤ 5, l ≤ 4 with at most 20,000 vertices, and for every t from n to 3k(n − 1) + 3, capped at |V|. That is 1,178 cases, with no failure. It needs OR-Tools.
- A separate exact CP-SAT search, not using this construction, found equitable t-colourings for every t from n to Δ + 1 in 12 cases up to 255 vertices. Among them are (l,n,k) = (3,3,3), (2,4,4), (4,3,3) and (3,3,5).

## Earlier work

- Theorem 3.3 of the same paper covers t = n. Hajnal–Szemerédi (1970) covers t ≥ Δ + 1.
- The journal version, *Gap one bounds for the equitable chromatic number of block graphs* (Discrete Applied Mathematics 354 (2024) 15–28, doi:10.1016/j.dam.2023.09.032), is unread. We do not know whether Question 3.6 appears there, or whether it is answered there.
- Later papers by the same group, and the papers citing them, treat other questions. Furmańczyk–Mkrtchyan, *Block graphs — some general results and their equitable colorings* (arXiv:2402.05289; DAM 2026), proves a gap-free spectrum for a subclass of GLS block graphs, a different family. The DMTCS 2022 paper by the same authors (arXiv:2009.12784) does not address it. Lauri (arXiv:2608.14517; DAM 2026) disproves the gap-one conjecture. Z. He, *An absolute factor for equitable colouring of block graphs* (Zenodo / WRS-P004175, Dec 2026), treats a constant-factor question. The Springer handbook chapter *Equitable Coloring of Graphs* (2024) is unread.
- Searches of GitHub (issues, READMEs, code, including isitsolved/journal and kyleglsn22-spec/open-problems-lab, which formalises Lauri's disproof), Z. He's catalogue, the usual claimant READMEs, and OpenAlex titles and citers found no answer to Question 3.6.
