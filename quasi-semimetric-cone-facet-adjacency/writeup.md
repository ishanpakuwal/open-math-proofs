# Which facets of the quasi-semimetric cone are adjacent (all n)

**AI-assisted proof (Claude)**

## The question

M. Deza, M. Dutour and E. Panteleeva, "Small cones of oriented semi-metrics", Amer. J. Math. Management Sci. 22 (2002); arXiv math/0111145 (v3, April 2002).

QMET\_n is the cone of quasi-semimetrics on n points: vectors d = (d\_xy) indexed by ordered pairs x ≠ y with

- NN\_xy: d\_xy ≥ 0, and
- OT\_ij,k: d\_ik + d\_kj − d\_ij ≥ 0 (i, j, k distinct).

OMCUT\_n ⊆ QMET\_n is the cone spanned by the oriented multicuts δ'(S\_1, …, S\_q): for an ordered partition of [n], δ'\_xy = 1 if x lies in an earlier block than y, and 0 otherwise. Both cones have dimension N = n(n − 1).

Two facets are adjacent when they meet in a face of dimension N − 2. Two inequalities *conflict* when, on some coordinate, one has a positive coefficient and the other a negative one. The paper proves (Theorem 6) that conflicting facets are not adjacent, and that NN\_ab and NN\_a'b' are not adjacent when a' = b or b' = a. It then states:

> **Conjecture 1** (i) A triangle facet is adjacent to a facet if they are non-conflicting; (ii) the non-negativity facets NN\_ij and NN\_i'j' are adjacent if, neither i' = j, nor j' = i; (iii) the diameter of G\*\_QMETn is 2. (iv) The ridge graph G\*\_QMETn is induced subgraph of G\*\_OMCUTn. We checked by computer (i)-(iv) for n ≤ 7.

The adjacency rules first appear as Conjecture 3 of M. Deza and E. Panteleeva, "Quasi-semi-metrics, oriented multi-cuts and related polyhedra", European J. Combin. 21 (2000) (LIENS-99-1), proved there for n = 3 and 4 (Propositions 3 and 9). Their Conjectures 1 and 2 are the induced-subgraph and diameter claims.

## Answer

All four parts hold for every n ≥ 3.

**Theorem.** Let n ≥ 3.

1. Every OT\_ij,k and every NN\_xy is a facet of QMET\_n and of OMCUT\_n. For OMCUT\_n this is known (see "Earlier work").
2. Two distinct ones of these facets are non-adjacent, in QMET\_n and in OMCUT\_n alike, exactly when they conflict, or when they are NN\_ab and NN\_bc (c = a allowed). All other pairs are adjacent in both cones.
3. Hence the ridge graph of QMET\_n is the subgraph of the ridge graph of OMCUT\_n induced by the OT and NN facets, and it has diameter 2.

Everything is proved in Lean 4 with Mathlib, for every finite set of n ≥ 3 points (see "Lean").

## Proof

**Reduction to OMCUT\_n.** For a set T of one or two facets, let K(T) be the subspace where their equations hold, and let M(T) be the span of the oriented multicuts lying on all of T. Since OMCUT\_n ⊆ QMET\_n, both faces lie between M(T) and K(T):

M(T) ⊆ span(OMCUT\_n face) ⊆ span(QMET\_n face) ⊆ K(T).

The normals of distinct facets are independent, so dim K(T) = N − |T|. So if dim M(T) = N − |T|, the faces in both cones have dimension N − |T|. This gives the facet statement (|T| = 1) and adjacency (|T| = 2) in both cones at once. No witness points in QMET\_n are needed.

**Supports and patterns.** A pair of facets uses at most 6 points. Label them in order of first appearance. This gives a pattern on m ≤ 6 points (5 for NN pairs, which carry one extra point). Up to this labelling there are 60 patterns: 46 adjacent pairs, 12 non-adjacent pairs and 2 single facets.

**Lifting (every n).** Fix a pattern on m points, embedded in n points. Call a coordinate *outer* if one of its ends is outside the pattern.

- Every outer unit vector lies in M(T). Moving one outside point p between "inside the block with value s" and "a new block right after it" changes a multicut by Σ\_{x in that block} e\_(x,p). Moving it to "right before" changes it by Σ e\_(p,x). If the blocks of face multicuts on the pattern span R^m, these differences give every e\_(x,p) and e\_(p,x). Two outside points q and p work the same way, with all pattern points in one block.
- An inner vector Σ c\_k δ'(w\_k) on the pattern lifts by putting all outside points in a last block. The lift differs from the inner vector only on outer coordinates, which are already in M(T).

So dim M(T) = N − |T| for every n ≥ m, as soon as the pattern has two certificates on its own m points:

- a. for each inner coordinate off |T| fixed pivot coordinates, an integer combination of face multicuts equal to that unit vector off the pivots;
- b. for each pattern point, an integer combination of block indicators of face multicuts equal to its unit vector.

All coefficients are integers between −2 and 2. These certificates are exact, and Lean checks them by computation. It is close in spirit to the zero-lifting used for weak order polytopes.

**Non-adjacency (every n).** Up to reversal the conflicting pairs are:

- OT\_ij,k with NN\_ij. Then d\_ik + d\_kj = 0, so NN\_ik and NN\_kj are tight too.
- OT\_ij,k with OT\_ik,l. If l ≠ j, then d\_ij = d\_il + d\_lk + d\_kj ≥ d\_il + d\_lj ≥ d\_ij, so OT\_ij,l is tight too. If l = j, then d\_jk = d\_kj = 0.
- NN\_ab with NN\_bc. If c ≠ a, then NN\_ac is tight too. If c = a, then d\_ak = d\_bk for every k, so OT\_ak,b is tight.

In each of the 12 patterns this takes the form F + G = H + K, with K another facet. On the QMET face, 0 = F + G = H + K ≥ H ≥ 0, so H = 0 there. The normals of F, G and H are independent, so the face has dimension at most N − 3 in QMET\_n, and hence in OMCUT\_n.

**Diameter 2.** For each non-adjacent pattern, a facet M on the same pattern points satisfies the rule with both members of the pair. This is checked over all 12 patterns. So any two non-adjacent facets have a common neighbour, for every n ≥ 3. NN\_xy and NN\_yx are not adjacent, so the diameter is exactly 2.

## Lean

[lean/QuasiSemimetricFacets.lean](lean/QuasiSemimetricFacets.lean) (2,357 lines, Lean 4.36.0, Mathlib). It uses only the standard axioms (propext, Classical.choice, Quot.sound).

- **Definitions.** These follow the paper.
  - Points: any finite type α. Coordinates: ordered pairs of distinct points.
  - QMET α: all OT and NN inequalities hold.
  - OMCUT α: the cone (non-negative span) of the vectors mc c with mc c (x, y) = 1 if c x < c y, else 0, for c : α → ℕ. These are exactly the oriented multicuts.
  - Face dimension: the finrank of the real span of the face.
  - The rule: no coordinate with coefficients of opposite sign, and not NN\_ab, NN\_bc (c = a allowed), in either order.
- **Main theorems** (n = card α, N = n(n − 1)):
  - `QM.facets`: each valid OT or NN inequality cuts out faces of dimension N − 1 in both cones.
  - `QM.adjacency_rule` (n ≥ 3): for distinct valid F and G, the QMET face has dimension N − 2 iff the rule holds, and the same for OMCUT.
  - `QM.induced_subgraph`: adjacent in QMET iff adjacent in OMCUT.
  - `QM.diameter_two`: non-adjacent facets have a common neighbour, and a non-adjacent pair exists.
- **Computation.** The 60 patterns' certificates are checked by `decide +kernel`. So is the claim that every first-appearance labelling is one of them. Everything else is proved in general.
- **Generator.** [scripts/lean-generator](scripts/lean-generator) holds the Python that produced the certificate tables (pat.py, cert.py, ncert.py, gen.py), written when the Lean proof was split over several files. It plays no part in the proof.

## Earlier work and caveats

- **The facet statement for OMCUT\_n is known.** OMCUT\_n is the cone over the weak order polytope at the one-block partition, via x\_ab = 1 − d\_ba. Under that map NN becomes x\_ij ≤ 1 and OT becomes transitivity. Both are facets for every n ≥ 3 by S. Fiorini and P. C. Fishburn, "Weak order polytopes", Discrete Math. 275 (2004), after R. Gurgel's 1992 thesis. We saw this through arXiv 2008.03799 ((1a)–(1c) and Lemma 1) and did not read Fiorini–Fishburn itself. So part 1 for OMCUT\_n is not new, and neither is the conjecture of Deza–Dutour, math/0201011, that these inequalities are facets of OMCUT\_n.
- **The adjacency rule was still open in later surveys.** M. M. Deza, E. I. Deza and M. Dutour Sikirić, Chebyshevskii Sbornik 16(2) (2015) 79–92, still state it as a conjecture. So does E. Deza's survey in Chebyshevskii Sbornik 20(2) (2019), Section 6.
- **Not read:** the 2016 book by M. M. Deza, E. Deza and M. Dutour Sikirić, "Generalizations of finite metrics and cuts" (World Scientific), and the 2020 survey. The book may discuss the adjacency rule.
- **Related, no overlap:** Eriksson, AIRR ARR-2026-4P6XWJCDFA8PABFZ (22 December 2026), concerns extreme rays (the paper's Conjectures 4 and 2(ii)).
- **Citers and searches:** OpenAlex lists 12 citing works (W2134570984), checked by title. Of these, Dokuchaev, Mandel and Plakhotnyk, Discrete Math. 2021 (arXiv 2005.05492), proves the paper's symmetry-group conjecture, not adjacency. Searches of GitHub issues, repositories and code, indexes of AI-written preprints and results, and DataCite found no claim.
- **Scope:** part (iv) concerns only the OT and NN facets of OMCUT\_n. The paper's Conjecture 3, on further facets of OMCUT\_n, is not addressed.
