# Codes with a multiplier vector of maximum trace dimension

**AI-assisted proof (Claude)**

**Source.** Márton Erdélyi, Pál Hegedüs, Sándor Z. Kiss and Gábor P. Nagy, *On linear codes with random multiplier vectors and the maximum trace dimension property*, [arXiv 2309.00687](https://arxiv.org/abs/2309.00687) (2023), published in the Journal of Mathematical Cryptology 18 (2024), [doi:10.1515/jmc-2023-0022](https://doi.org/10.1515/jmc-2023-0022). After Lemma 2 (Lemma 6 in the journal version) the authors write: "We conjecture that the converse of Lemma 2 holds as well."

## The question

Let C be a linear code of length n and dimension k over F_{q^m}. For a multiplier vector a with nonzero entries, C_a = {(a_1x_1, …, a_nx_n) : x ∈ C}. The trace code Tr(C_a) is the F_q-linear code obtained by applying the trace F_{q^m} → F_q to every coordinate. Its dimension is at most mk, and C_a has *maximum trace dimension* when equality holds. This property matters for alternant codes (such as Goppa codes) in code-based cryptography.

For 1 ≤ i ≤ k let d_i(C) be the least support size of an i-dimensional subcode of C.

- **Lemma 2 (proved in the paper).** If some C_a has maximum trace dimension, then d_i(C) ≥ im for all 1 ≤ i ≤ k.
- **Conjecture (the converse).** If d_i(C) ≥ im for all 1 ≤ i ≤ k, then some C_a has maximum trace dimension.

## The answer

**Theorem.** The conjecture is true. Together with Lemma 2: some multiplier vector gives maximum trace dimension if and only if d_i(C) ≥ im for every i. The proof works for any finite separable field extension L/K in place of F_{q^m}/F_q.

## Proof

*Reformulation.* By Lemma 1 of the paper, C_a has maximum trace dimension exactly when the F_q-linear map x ↦ (Tr(a_1x_1), …, Tr(a_nx_n)) is injective on C. View C as an F_q-space V of dimension N = mk. Each coordinate j gives the space of functionals

  W_j = {x ↦ Tr(a x_j) : a ∈ F_{q^m}} ⊆ V*.

The map is injective exactly when the chosen functionals x ↦ Tr(a_j x_j) span the dual space V*. So we must pick one element of each W_j so that the picked elements span V*. If a_j = 0 is picked, replace it by 1: this only adds a functional, so the span stays V*.

*Rado's theorem.* For subspaces W_1, …, W_n of an N-dimensional space, such a choice exists if and only if, for every set S of coordinates,

  dim(Σ_{j∈S} W_j) ≥ |S| − (n − N).

This is Rado's theorem on independent transversals, for the matroid of the vector space.

*Checking the condition.* Because the trace form is nondegenerate, a codeword x is killed by every functional in W_j exactly when x_j = 0. So the common kernel of Σ_{j∈S} W_j is the subcode D_S = {x ∈ C : x_j = 0 for all j ∈ S}, an F_{q^m}-subspace, and

  dim(Σ_{j∈S} W_j) = mk − m·dim D_S.

The condition therefore reads m·dim D_S ≤ n − |S|. This is clear if D_S = 0. Otherwise D_S is a subcode of dimension i = dim D_S whose support avoids S, so n − |S| ≥ |supp D_S| ≥ d_i(C) ≥ im. ∎

*Rado's theorem for subspaces, proved directly.* Use induction on Σ dim W_j. If every W_j has dimension at most 1, the condition for S = everything says the generators span. Otherwise some W_1 has dimension at least 2. Write W_1 = A + B with A and B proper subspaces of W_1, and replace W_1 by A or by B. If both replacements break the condition, there are sets T_1, T_2 not containing 1 with dim(A + X_{T_1}) ≤ |T_1| − (n−N) and dim(B + X_{T_2}) ≤ |T_2| − (n−N), where X_T = Σ_{j∈T} W_j. The dimension formula dim P + dim Q = dim(P + Q) + dim(P ∩ Q) gives

  dim(A + X_{T_1}) + dim(B + X_{T_2}) ≥ dim(W_1 + X_{T_1∪T_2}) + dim X_{T_1∩T_2} ≥ |T_1| + |T_2| + 1 − 2(n−N),

which is a contradiction.

## What Lean checks

`lean/MaxTraceDimension.lean` (Lean 4.36.0, Mathlib, 372 lines) proves everything above with nothing assumed. It uses only the standard axioms propext, Classical.choice and Quot.sound. The trace code, the multiplier action, supports and maximum trace dimension are defined literally from the paper.

- `TraceDim.exists_multiplier_iff_finite`: for finite fields K ⊆ L, some multiplier vector with nonzero entries gives maximum trace dimension if and only if every nonzero subcode D of C has |supp D| ≥ m·dim D. That condition is the same as d_i(C) ≥ im for all i.
- `TraceDim.exists_multiplier_iff`: the same for any finite separable extension.
- `TraceDim.exists_multiplier`: the conjectured direction.
- `TraceDim.support_bound_of_maxTraceDim`: Lemma 2 of the paper.
- `TraceDim.rado`: Rado's theorem for subspaces, in the spanning form used here.

`small_codes_check.py` is the computer check run before the proof. It tested every code over F_4 of length at most 5 that satisfies the hypothesis, and found no counterexample.

## Remarks

The proof shows that a good multiplier exists but does not count them. The paper's experiments concern the proportion of good multipliers, which this result says nothing about.

## Earlier work

No earlier proof or disproof was found on 27 December 2026. The search covered arXiv, GitHub (repositories, code and issues, including Google DeepMind's formal-papers-2023 entry for this paper, which lists the conjecture as open), Zenodo and DataCite (deleted records included), and the web. The published journal version (2024) still states it as a conjecture. Rado's theorem itself is classical (R. Rado, 1942).
