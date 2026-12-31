# Same refined spectra do not make complements cospectral

**AI-assisted proof (Claude)**

## The question

Hayat, Javaid and Koolen, *Graphs with two main and two plain eigenvalues* (arXiv 1612.00589; Appl. Anal. Discrete Math. 11 (2017) 244–257), Section 3. Their definitions:

> For an eigenvalue θ of a real symmetric matrix T with multiplicity m, the plain multiplicity p of θ is defined by dim(ξ\_T(θ) ∩ j^⊤). [...] Note that p ≤ m ≤ p + 1 and θ is main if and only if m ≠ p and plain if and only if p ≠ 0. We can define refined spectrum of T by r, s; µ₁, …, µ\_r; [π₁]^{p₁}, …, [π\_s]^{p\_s}, where µ\_i for i = 1, …, r are the main eigenvalues of T and π\_i for i = 1, …, s are the plain eigenvalues of T with corresponding plain multiplicities p\_i.

Here ξ\_T(θ) is the eigenspace and j^⊤ the space of vectors orthogonal to the all-ones vector j. They note that the cospectral pair K₁,₄ ∪ K₁ and C₄ ∪ 2K₁ has different refined spectra, and ask:

> **Question 3.4.** Suppose that the graphs Γ₁ and Γ₂ have the same refined spectra. Are their complements cospectral?

They add: "In general, the answer is probably no."

## The result

**The answer is no** (complete in Lean). This confirms the authors' guess. The pair below came from a short exhaustive search over small graphs. The smallest examples have 6 vertices.

- Γ₁ on {0,…,5}: edges 01, 14, 15, 23, 24, 25, 45 (connected, degrees 1,1,3,3,3,3).
- Γ₂ on {0,…,5}: edges 01, 02, 03, 04, 05, 23, 45, the cone over K₁ ∪ 2K₂ (connected, degrees 5,1,2,2,2,2).

Both have characteristic polynomial (x − 1)(x + 1)²(x³ − x² − 5x + 1), and the same refined spectrum

  3, 2; µ₁, µ₂, µ₃; [−1]², [1]¹,

where µ₁ ≈ −1.903, µ₂ ≈ 0.194 and µ₃ ≈ 2.709 are the roots of x³ − x² − 5x + 1. The complements have characteristic polynomials

- x²(x + 2)(x³ − 2x² − 4x + 4) for the complement of Γ₁ (2 triangles),
- x³(x + 2)(x² − 2x − 4) for the complement of Γ₂ (4 triangles),

so the complements are not cospectral.

**Why it can happen.** The spectrum of the complement J − I − A depends on the main angles (the lengths of the projections of j onto the eigenspaces), not only on which eigenvalues are main. The refined spectrum records which eigenvalues are main but not their angles. Here the main angles differ.

**Computed (exhaustive, connected graphs).** Classes of graphs with the same refined spectrum whose complements split into more than one spectrum: 1 class on 6 vertices, 10 on 7, 97 on 8. None of them has an integral spectrum.

## The proof

1. *Same refined spectra.* There is a real invertible matrix P with A₁P = PA₂ and jᵀP = 2jᵀ. Its double 2P is the integer matrix in the Lean file, with det(2P) = −704. Then v ↦ Pv maps each eigenspace ξ\_{A₂}(θ) onto ξ\_{A₁}(θ). It also maps j^⊤ onto j^⊤, since ⟨j, Pv⟩ = ⟨Pᵀj, v⟩ = 2⟨j, v⟩. So m and p agree for every θ, and the refined spectra are equal. P is not orthogonal, which is why the main angles can change.
2. *Complements.* Evaluating the characteristic polynomials of the complements at 1 gives det(I − Ā₁) = −3 and det(I − Ā₂) = −15.

## Lean

[lean/RefinedSpectrum.lean](lean/RefinedSpectrum.lean) (single file, 191 lines, Lean 4.36.0 with Mathlib v4.36.0, standard axioms only: propext, Classical.choice, Quot.sound; no native\_decide).

- Definitions taken from the paper, for any real square matrix: `jPerp` (the vectors orthogonal to j), `eig T θ` (the eigenspace), `mult` (its dimension m), `plainMult` (the dimension of eig ⊓ jPerp, i.e. p), `IsMain T θ := mult ≠ plainMult`, and `SameRefined A B` (for every θ: main for A iff main for B, and equal plain multiplicities).
- General lemma `sameRefined_of_conj`: an invertible P with AP = PB and jᵀP = c·jᵀ, c ≠ 0, gives the same refined spectra.
- The graphs `G1`, `G2` are Mathlib `SimpleGraph (Fin 6)`, and the matrices are Mathlib's `adjMatrix`. Kernel `decide` checks A₁(2P) = (2P)A₂, jᵀ(2P) = 2jᵀ, det(2P) = −704, the two determinants −3 and −15, and the triangle traces 12 and 24.
- Headline `RefSpec.question_3_4_negative`: there are graphs Γ₁, Γ₂ on 6 vertices with the same refined spectra (for the real adjacency matrices) whose complements have different characteristic polynomials.

Not in Lean: the explicit values of the refined spectrum (Lean proves equality without computing it), connectedness (by inspection), and the counts for 7 and 8 vertices.

## Earlier claims

None found (31 December 2026):

- the 10 works OpenAlex lists as citing the paper (texts or abstracts; none treats refined spectra of complements);
- GitHub issue, code and README searches ("refined spectrum", "plain eigenvalue", the arXiv id, author names), and indexes of AI-written preprints and results.

arXiv has only v1 of the paper. The journal version (AADM, doiserbia) could not be reached from here, so we have not checked that Question 3.4 is still in it.

## Files

- [lean/RefinedSpectrum.lean](lean/RefinedSpectrum.lean): the Lean proof.
- [scripts/search\_atlas.py](scripts/search_atlas.py): the search over all graphs with at most 7 vertices (networkx atlas).
- [scripts/search\_geng.py](scripts/search_geng.py) n: the search over connected graphs on n vertices (nauty geng).
- [scripts/find\_similarity.py](scripts/find_similarity.py): solves A₁P = PA₂, jᵀP = jᵀ for P (sympy).
