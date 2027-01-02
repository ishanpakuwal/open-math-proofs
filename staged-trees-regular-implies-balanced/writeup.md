# Every regular staged tree is balanced

**AI-assisted proof (Claude)**

**Source.** C. Görgen, M. Leonelli, O. Marigliano, "The curved exponential family of a staged tree", Electron. J. Statist. 16 (2022), doi 10.1214/22-EJS1984, [arXiv:2010.15515](https://arxiv.org/abs/2010.15515) (v3, Jan 2022). Their Proposition 3 says balanced staged trees are regular. Conjecture 1 states the converse: *all regular staged trees are balanced*. The authors checked it only for binary trees with three levels.

**Result.** Conjecture 1 is true. In fact, in a regular staged tree the interpolating polynomial of every subtree depends only on its downward-pointing path. It is the image of that path's monomial under one multiplicative map F.

## Setting (the paper's notation)

- A staged tree has labels θ\_{S,j}: S is a stage and j an edge position. Vertices in one stage have the same number of edges and the same labels.
- Each floret has a chosen downward-pointing edge. Within a stage it sits at the same position κ = κ\_S. This is implicit in the paper's definitions, which write t\_{sκ} and N\_{sκ} with the κ of v\_i.
- For a vertex v, N\_v is the product of the labels on the downward-pointing path from v to a leaf. t\_v is the interpolating polynomial, a formal sum over all v-to-leaf paths. A leaf has N = t = 1.
- v\_{ij} is the j-th child of v\_i.
- As in the paper's own polynomial ring, labels of different stages are independent variables, and "balanced" is a formal polynomial identity (under the sum-to-one constraints every t equals 1, so the condition is only meaningful formally).
- "Regular" can be read formally or on the sum-to-one parameter space. There the labels are pairwise non-proportional irreducible linear forms in the free parameters, so by unique factorisation both readings give the same monomial condition.
- The tree is **regular** if N\_{ij} N\_{sκ} = N\_{sj} N\_{iκ} for all v\_i, v\_s in one stage and all j (paper, eq. (6) and the definition after Prop. 2).
- The tree is **balanced** if t\_{ij} t\_{sκ} = t\_{sj} t\_{iκ} for the same pairs.

## Proof

**Step 1 (stage constants).** Suppose the tree is regular. Then the Laurent monomial c\_{S,j} := N\_{wj}/N\_{wκ} is the same for every vertex w of stage S. Also c\_{S,κ} = 1. Each N is a product of downward labels θ\_{T,κ\_T}, so c\_{S,j} involves only those labels.

**Step 2 (no cycles).** Say S *depends on* T if θ\_{T,κ\_T} occurs in some c\_{S,j} with a nonzero exponent.
- Fix any vertex w of S. The exponent of θ\_{T,κ\_T} in N\_{wj} and in N\_{wκ} then differs.
- So one of these downward paths contains a T-vertex, and every S-vertex has a T-vertex below it.
- A cycle S\_1 → S\_2 → … → S\_1 would give an infinite strictly descending chain of vertices in a finite tree.

So the dependence relation is acyclic, and no stage depends on itself.

**Step 3 (the map F).** Define F on the downward labels by recursion along a topological order of the stages, dependencies first:

  F(θ\_{S,κ\_S}) := θ\_{S,κ\_S} + Σ\_{j ≠ κ\_S} θ\_{S,j} · F(c\_{S,j}).

Here F is extended multiplicatively to Laurent monomials, F(Π θ^{e}) = Π F(θ)^{e}.
- By induction, each F(θ) is a subtraction-free rational expression in the labels.
- It is therefore positive when all labels are 1, hence nonzero, so negative exponents are allowed.

**Step 4 (t = F(N)).** We show t\_v = F(N\_v) for every vertex v, by induction on the height of v.
- Leaves: 1 = F(1).
- Let v lie in stage S, and write κ = κ\_S. By the induction hypothesis, Step 1 and multiplicativity:

  t\_v = Σ\_j θ\_{S,j} t\_{vj} = Σ\_j θ\_{S,j} F(N\_{vj}) = F(N\_{vκ}) Σ\_j θ\_{S,j} F(c\_{S,j}) = F(N\_{vκ}) F(θ\_{S,κ}) = F(N\_v).

**Step 5 (balanced).** For v\_i, v\_s in one stage, regularity and multiplicativity give

  t\_{ij} t\_{sκ} = F(N\_{ij} N\_{sκ}) = F(N\_{sj} N\_{iκ}) = t\_{sj} t\_{iκ}. ∎

So, with the converse, which is the authors' own Proposition 3 (proved in the paper by taking the constant term in the non-downward labels), **regular ⇔ balanced**. A corollary: in a regular staged tree, two vertices with the same downward monomial have the same interpolating polynomial.

## Lean

`lean/RegularBalanced.lean` (209 lines, Lean 4.36 with Mathlib) is **complete** and uses only the standard axioms.
- Main statements: `STG.balanced_of_regular` (Conjecture 1), `STG.regular_of_balanced` (the authors' Proposition 3, re-proved here in Lean) and `STG.regular_iff_balanced`.
- Definitions:
  - Trees are an inductive type, with a node carrying a stage s and children `Fin (d s) → Tree`.
  - The downward edge is a fixed κ s for each stage.
  - t and N lie in `MvPolynomial (Σ s, Fin (d s)) ℤ`.
  - "Regular" and "Balanced" are stated for every pair of vertices (subtrees) in one stage.
- Differences from the hand proof:
  - The Lean file works in the fraction field.
  - It defines F(θ\_S) = t\_w / t\_{wκ}, where w is an S-vertex of minimal height.
  - Step 4 is done by induction on height: the minimal choice of w makes its children lower than any S-vertex. This replaces Step 2.
  - The converse sets every non-downward label to zero, which maps t to N.

## Checks

- `scripts/exhaustive_check.py N`: every tree with N internal vertices and floret sizes 2 or 3, under every staging. Regular and not balanced: none for N ≤ 6.
- `scripts/random_check.py`: about 1.2 million random trees with 5 to 11 internal vertices, and about 2.2 million regular stagings built by random merges. No counterexample.
- The random search is consistent with the proof; the proof does not rely on it.

## Earlier claims (2 Jan 2027)

- The journal version still states Conjecture 1. A Markdown copy of the EJS paper on GitHub was checked.
- Checked with nothing found:
  - arXiv-id code search; GitHub issue, README and code searches ("staged tree" with balanced/regular), including the isitsolved journal;
  - Z. He's title catalogue and DataCite "staged tree" since Jan 2026;
  - OpenAlex title searches;
  - the 16 OpenAlex citers by title, and the full TeX of Duarte–Ananiadi/Görgen et al. "Staged tree models with toric structure" (2107.04516; it does not discuss regularity).
- Görgen's Warwick thesis record (figshare, deposited Sept 2026) is the 2017 PhD thesis "An algebraic characterisation of staged trees". It predates the conjecture, and its abstract does not mention regularity. The full text was not read.
- Also searched: README searches for the author surnames (Görgen/Goergen, Leonelli, Marigliano) found only R packages and a paper list. The KAVentures/conjectures README and catalogue have no staged-tree entry.
