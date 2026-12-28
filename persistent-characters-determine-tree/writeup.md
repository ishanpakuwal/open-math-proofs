# 2n − 4 persistent characters determine a rooted binary tree

**AI-assisted proof (Claude)**

## The question

K. Wicke and M. Fischer, "Combinatorial views on persistent characters in phylogenetics" (arXiv 1802.02520; Adv. Appl. Math. 2020), Theorem 4: for every rooted binary phylogenetic X-tree T with n leaves, 2n − 3 binary characters, together with their persistence status on T, can be listed so that no other rooted binary X-tree gives all of them the same status.

The question was posed by M. Steel. The authors' discussion states:

> "This search yielded that 3, 4 and 6 characters, respectively, together with their persistence status are sufficient to determine all possible trees. Thus, we conjecture that the bound suggested by Corollary 4, which would have been 5, 7 and 9, respectively, is not tight for any value of n."

## Result

**Theorem.** For every n ≥ 4 and every rooted binary phylogenetic X-tree T with |X| = n, there are 2n − 4 binary characters whose persistence statuses on T are shared by no other rooted binary X-tree. So the bound 2n − 3 is never tight, as conjectured.

**Remark (n = 3).** For n = 3 every binary character is persistent on every rooted tree: every subset of X is ∅, a cluster, or X minus one leaf. So no list of characters distinguishes the three trees, and Theorem 4 of the paper needs n ≥ 4. For n ≤ 2 there is only one tree.

**Computed.** The exact worst-case numbers are 3, 4, 6, 7 for n = 4, 5, 6, 7. This matches the authors' 3, 4, 6, and n = 7 is new (CP-SAT set cover, one tree of each shape, `check_minimum.py`). The true growth rate stays open.

## Proof

**Persistence through clusters.** Write cl(T) for the clusters of T, including X and the singletons. A character with ones-set S is persistent on T if and only if S = ∅, or S = A \ B with A ∈ cl(T) and B ∈ cl(T) ∪ {∅}, B ⊆ A. The 0→1 change sits on the edge above A (the root edge if A = X), and the 1→0 change on the edge above B.

**Rootings.** Let T^u be the unrooted version of T. The rooted binary trees T′ with T′^u = T^u correspond one-to-one to the edges e of T^u. For the rooting at e, the clusters are X and, for every edge f, the side of f that does not contain e (for f = e, both sides).

**Step 1 (the paper's Theorem 3).** For each of the n − 3 non-trivial splits C | X∖C of T^u, list the characters with ones-sets C and X∖C. Both are persistent on T. Wicke and Fischer prove that any rooted binary tree on which all 2(n − 3) of them are persistent has the same unrooted version T^u. So it remains to separate T from the other rootings of T^u with two more characters.

Let the root of T have children a and b, with leaf sets L and R, |L| ≥ |R|. Let e₀ be the edge of T^u that carries the root: it joins a and b, and it is the pendant edge of b if R = {b}.

**Step 2a: |R| ≥ 2.** Write L = L₁ ∪ L₂ and R = R₁ ∪ R₂ for the leaf sets of the children of a and b. For i = 1, 2, let E(Lᵢ) be the edges of the subtree for Lᵢ, together with the edge joining it to a; define E(Rᵢ) the same way. Take S₁ = L₁ ∪ R₁ and S₂ = L₂ ∪ R₂.

*Claim:* S₁ is persistent for the rooting at e if and only if e ∈ E(L₂) ∪ E(R₂).

- If e ∈ E(L₂), then L₁ ∪ R is the side of the edge joining a to L₂ away from e, and R₂ is a side away from e. So S₁ = (L₁ ∪ R) ∖ R₂ is persistent. The case e ∈ E(R₂) is symmetric.
- Otherwise e ∈ E(L₁) ∪ {e₀} ∪ E(R₁). Let A be a cluster containing S₁. If A ≠ X, then A is the leaf set of the component of T^u − f that avoids e. That component contains leaves of L₁ and R₁, so it contains the path between them, which runs through a, e₀ and b. Every edge in E(L₁) ∪ {e₀} ∪ E(R₁) lies on such a path between leaves of S₁, so the component would contain e. This is a contradiction, so A = X.
- Then B = X ∖ S₁ = L₂ ∪ R₂. But L₂ ∪ R₂ is not a side of any edge: a component containing leaves of both L₂ and R₂ contains a and b, and so also all of L₁ or all of R₁, unless the deleted edge lies in E(L₁) or E(R₁). In that case the component still contains R₁ or L₁. So S₁ is not persistent.

The same holds for S₂ with the indices swapped. Both characters are non-persistent on T (e = e₀). The rootings at which both are non-persistent are E(L₁) ∪ {e₀} ∪ E(R₁) and E(L₂) ∪ {e₀} ∪ E(R₂), and these share only e₀.

**Step 2b: R = {b}.** Then |L| = n − 1 ≥ 3, so at most one child of a is a leaf, and L has at least two leaves u ≠ v that are not children of a. Take S\_u = X ∖ {b, u} and S\_v = X ∖ {b, v}.

*Claim:* S\_u is persistent for the rooting at e if and only if e is the pendant edge of b or of u.

The clusters containing S\_u can only be S\_u, X ∖ {b}, X ∖ {u} and X.
- S\_u is a cluster, or X with B = {b, u}, only if {b, u} is a side of some edge. That needs b and u to have a common neighbour, which fails because b's only neighbour is a and u is not adjacent to a.
- X ∖ {b} is a cluster exactly for the rooting at b's pendant edge (then B = {u}).
- X ∖ {u} is a cluster exactly for the rooting at u's pendant edge (then B = {b}).

Both characters are persistent on T. Their common rootings are only b's pendant edge, which is T.

In both cases T is determined by 2(n − 3) + 2 = 2n − 4 characters. ∎

## Lean

`lean/Persistent.lean` (741 lines, Lean 4.36 with Mathlib, standard axioms only, no `sorry`, no `native_decide`) proves the theorem in full:

```
theorem Persist.persistent_2n_minus_4 (hn : 4 ≤ Fintype.card α) {T : Finset (Finset α)}
    (hT : IsTree T) :
    ∃ F : Finset (Finset α), F.card ≤ 2 * Fintype.card α - 4 ∧
      ∀ T', IsTree T' → (∀ S ∈ F, Pers T' S ↔ Pers T S) → T' = T
```

- A rooted binary phylogenetic tree on the leaf set α is given by its clusters (`IsTree`): X and every singleton are clusters, clusters are nonempty and pairwise nested or disjoint, and every cluster with at least two leaves is the disjoint union of two clusters.
- A character is given by its ones-set S, and `Pers T S` is the cluster form of persistence stated at the start of the proof: S = ∅, or S = A ∖ B with A a cluster and B a cluster or ∅, B ⊆ A. This is equivalent to the paper's definition (root in state 0, at most one 0→1 change followed below it by at most one 1→0 change, the root edge allowed for the 0→1 change): the leaves in state 1 are exactly those below the 0→1 edge and not below the 1→0 edge.
- The set F has at most 2n − 4 characters for every n ≥ 4.
- The Lean proof does not cite the paper's Theorem 3. It works with clusters only: if a cluster C of T and its complement are both persistent on T′, then C or X ∖ C is a cluster of T′; the two extra characters then rule out every cluster of T being replaced by its complement, so every cluster of T is a cluster of T′, and two binary trees with nested cluster sets are equal.

## Checks (computed)

- `check_construction.py` (run as `python3 check_construction.py n`; it loads the tree list from `check_minimum.py` in the same folder) builds exactly these 2n − 4 characters for every rooted binary tree with n = 4, 5, 6, 7 leaves (15, 105, 945, 10,395 trees). For each, it checks against every other tree on the same leaves that the statuses single out T. All pass.
- `check_minimum.py` (run as `python3 check_minimum.py n`, needs `ortools`) computes the exact minimum for each tree shape (n = 4 to 7).

## Notes

- Step 1 is the paper's own Theorem 3 (a Buneman-type theorem for persistent characters). The hand proof cites it; the Lean proof reproves what is needed by working with clusters. Step 2 replaces the paper's three-character Lemma 9 by two characters.
- No earlier answer was found. Searched: GitHub issues, READMEs and code by arXiv id and "persistent characters"; collections of AI-written results; the four OpenAlex citers of the journal version, including Bouckaert–Fischer–Wicke, "Combinatorial perspectives on Dollo-k characters" (arXiv 2011.13479; searched, it does not revisit the question); and an OpenAlex title search. Wicke's PhD thesis (*Novel Aspects of Mathematical Phylogenetics*, Greifswald 2020) could not be opened; its abstract does not mention persistent characters. The latest arXiv version (v5) still states the conjecture.
