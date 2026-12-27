# Wilf-equivalence of the binary tree patterns (31245, 0-1-) and (31245, 1-0-)

AI-assisted proof (Claude)

## The problem

**Source.** P. Gregor, T. Mütze and Namrata, *Combinatorial generation via permutation languages. VI. Binary trees*, arXiv:2306.08420 (v1 June 2023; v4 is current). Also in Namrata's PhD thesis (Warwick, 2024; supervisor T. Mütze).

**Where it is open.**
- Table 3 marks the pattern (31245, 1-0-) with a question mark. The text says "the match has not been proved formally for all n, but was only verified experimentally for n ≤ 12 (so this is an open problem)".
- Section 8 says: "It remains an open problem to find a bijection between the tree patterns (31245, 0-1-) and (31245, 1-0-), or between any of their Wilf-equivalent patterns."
- Section 9 (Open Problems) repeats it.

The paper proves that (31245, 0-1-) is counted by OEIS A176677, through its Lemmas 17 and 23. For (31245, 1-0-), the count is known only up to n = 12. The open-problems catalogue 10m-u/open-problems-catalog lists this as Q4758 ("are the numbers of trees in T_n avoiding A and avoiding B equal?"), still open as of 12 October 2026.

**Patterns** (paper, Section 2.2). The tree 31245 has root r, left child a, a's right child b, right child c of r, and c's right child d. A contiguous edge (e = 1) must map to a child in the host tree. A non-contiguous edge (e = 0) must map to a descendant in the same-side subtree. "-" means either value gives the same class.
- **A = (31245, 0-1-):** a ∈ L(r), b ∈ R(a), c = c_R(r), d ∈ R(c).
- **B = (31245, 1-0-):** a = c_L(r), b ∈ R(a), c ∈ R(r), d ∈ R(c).

## Result

**Theorem.** For every n ≥ 0, the number of binary trees with n nodes that avoid A equals the number that avoid B. Both equal A176677(n+1): 1, 1, 2, 5, 14, 41, 123, 375, 1158, 3615, … In particular, the Table 3 entry for (31245, 1-0-) is correct for every n.

This settles the equality of the counts. The paper's wider wish for an *elegant bijection* (to Motzkin paths, or between the two classes) is not addressed here. The proof below is by counting.

## Proof

Write T = (L, R) for the tree with left subtree L and right subtree R. An occurrence of a pattern lies entirely inside the subtree of the node r it uses as root. So T avoids a pattern if and only if L and R avoid it and there is no occurrence with r at the root of T.

**Root occurrences.** Call a tree a *left path* if no node has a right child. Say "root-right" when the root has a right child.
- A occurs at the root of T = (L, R) if and only if L is not a left path and R is root-right. A node a of L with a node b in R(a) exists exactly when some node of L has a right child. A node d in R(c_R(r)) exists exactly when R's root has a right child.
- B occurs at the root of T = (L, R) if and only if L is root-right and R is not a left path. This is the same argument with the roles swapped.

**Counting.** For X ∈ {A, B}, let f_X(n) be the number of X-avoiders with n nodes. Also define:
- g_X(n): the X-avoiders that are left paths;
- h_X(n) = f_X(n) − g_X(n): the X-avoiders that are not left paths;
- m_X(n): the X-avoiders whose root has no right child;
- q_X(n) = f_X(n) − m_X(n): the X-avoiders that are root-right.

The following hold for both classes:
1. The left path with n nodes avoids both patterns, and it is the only left path of that size. So g_X(n) = 1.
2. A tree whose root has no right child is (L, ∅). It avoids X exactly when L does, because the root condition fails when R is empty. So m_X(0) = 1 and m_X(n+1) = f_X(n).

These numbers are the same for A and B, once f_A = f_B is known up to n.

Split the condition "no root occurrence" into two disjoint cases. For A, either L is a left path, or L is not a left path and R is not root-right. For B, either L is not root-right, or L is root-right and R is a left path. This gives, with j = n − i:

  f_A(n+1) = Σ_{i=0}^{n} [ g(i) f(j) + h(i) m(j) ],
  f_B(n+1) = Σ_{i=0}^{n} [ m(i) f(j) + q(i) g(j) ].

Assume f_A = f_B (= f) up to n. Then g, h, m and q also agree up to n. Reverse the second sum (i ↔ j) and use g = 1, h = f − 1 and q = f − m. The (i, j) terms become:

  A: f(j) + (f(i) − 1) m(j),  B: m(j) f(i) + f(j) − m(j).

These are equal. So f_A(n+1) = f_B(n+1), and induction proves the theorem. ∎

**The count is A176677.** Substitute g = 1 and h = f − 1, and use m(0) = 1, m(k+1) = f(k). The A-recursion becomes f(n+2) + 1 = 2 f(n+1) + Σ_{p=0}^{n} f(p) f(n−p), with f(0) = f(1) = 1. This is the paper's recursion (7), which is exactly the defining recurrence of A176677, shifted by one: f(n) = A176677(n+1).

## What is checked, and how

- **Lean 4 + Mathlib** (`TreePatterns.lean`, no `sorry`, standard axioms only: propext, Classical.choice, Quot.sound). It covers:
  - The containment of A and B, defined literally as in the paper's Section 2.2. Nodes are addressed by root paths, and all five pattern vertices are required to be nodes.
  - `avA_iff`, `avB_iff`: the literal definition is equivalent to the recursive root test above.
  - `mem_trees`: `trees n` is exactly the set of binary trees with n nodes.
  - `wilf_equivalent`: for every n, the number of A-avoiders in `trees n` equals the number of B-avoiders.
  - `a176677_rec`: the common count satisfies the A176677 recursion.
  - The Lean file reads both "-" entries as 0 (non-contiguous), as the catalogue's statement does.
- **`check.py`** (output in `check_output.txt`):
  - A brute-force search for embeddings, written from the paper's definition and independent of the proof. For n ≤ 10 the A- and B-counts agree, for all four readings of the two "-" entries.
  - The proof's recursion reproduces the paper's Table 3 values for n ≤ 12, and the OEIS A176677 terms for n ≤ 26.

## Prior work and status

- **Claimed earlier.** DannyExperiments, "A subtree bijection for two mixed binary tree patterns" ([Zenodo 24719327](https://zenodo.org/records/24719327), 1 December 2026), gives an explicit bijection between the two families, which is what the authors asked for and proves more than the equal counts shown here. We read the abstract, not the paper. We rebuilt the map from the abstract's description and it works: a short argument by hand shows that it is a bijection for every size, and a computer check agrees up to 11 vertices. The proof here is a separate counting argument, checked in Lean from the definition of pattern containment.
- The authors' own v4 still lists the problem as open.
