# Bijections of p-subsets always keep some intersection size: proved for r ≥ 3p−1, and settled when min(p, r−p) ≤ 8

AI-assisted proof (Claude)

## The question

Write [r]^(p) for the family of p-element subsets of {1,…,r}. A map f : [r]^(p) → [r]^(p) *fixes an intersection* if some distinct x, y satisfy |f(x) ∩ f(y)| = |x ∩ y|.

V. Gruslys, *Degrees in oriented hypergraphs and sparse Ramsey theory* (arXiv 1311.7082, Question 24). Repeated as Question 7.31 of his Cambridge thesis *Tilings and other combinatorial results* (2018). Open-problem catalogue entry Q5034, last checked October 2026, no answer found.

> For what choices of r and p does every bijection f : [r]^(p) → [r]^(p) fix an intersection?

Gruslys gives a counting argument that settles r ≥ cp² for a large constant c. His stronger Conjecture 2 says every *nonconstant function* fixes an intersection unless r = 2p. That conjecture would give the bijection case for r ≠ 2p, and he checked it by computer for r ≤ 5.

## Results

Throughout, 1 ≤ p ≤ r − 1. For p = 0 or p = r there is only one set, so no two distinct sets exist and the statement is vacuously false.

**Theorem A.** Let 1 ≤ p ≤ r − 1. If r ≥ 3p − 1, every bijection of [r]^(p) fixes an intersection. By taking complements, the same holds when r ≤ (3p+1)/2.

**Theorem B (computer-assisted, exact rational arithmetic).** Every bijection fixes an intersection for every pair with 2p ≤ r ≤ 3p − 2 and p ≤ 8.

**Corollary.** For every pair with 1 ≤ min(p, r − p) ≤ 8, every bijection of [r]^(p) fixes an intersection. This answers the question completely in that range: the answer is "all pairs". For p = 2 and p = 3 this covers every r.

**Limits.** The linear-programming relaxation behind Theorem B is *feasible* at (r,p) = (19,9), (21,10), (23,10), (23,11), (24,11), (25,11), and (24,12) to (28,12). These are the only failures with p ≤ 12. So the method alone can't settle the band 2p ≤ r ≤ 3p − 2 for p ≥ 9. Whether a bijection that fixes no intersection exists there is still open. Such a bijection would also disprove Gruslys's Conjecture 2.

## Proof of Theorem A

Let N = C(r,p). Index the relations of the Johnson scheme by distance i = p − |x ∩ y| (i = 0, …, p). Let A_i be the 0/1 matrix of relation i, with valency v_i. Here A_0 = I and Σ_i A_i = J.

The A_i span a commutative algebra, the Bose–Mesner algebra. They have common eigenspaces V_0 = ⟨𝟙⟩, V_1, …, V_p, with orthogonal projections E_k, dimensions m_k = C(r,k) − C(r,k−1), and A_i = Σ_k P_i(k) E_k (Delsarte 1973). The basic identity we need is

  Σ_{i=0}^{p} (1/v_i) A_i ⊗ A_i = N Σ_{k=0}^{p} (1/m_k) E_k ⊗ E_k.   (∗)

Both sides are N times the orthogonal projection onto the Bose–Mesner algebra, written in two orthogonal bases: ⟨A_i, A_j⟩ = N v_i δ_ij and ⟨E_k, E_l⟩ = m_k δ_kl. Equivalently, (∗) is the orthogonality relation Σ_i P_i(k) P_i(l)/v_i = N δ_kl/m_k.

Let f be a bijection with permutation matrix P (P e_x = e_{f(x)}). Then tr(A_i P A_i Pᵀ) counts the ordered pairs (x,y) with |x ∩ y| = |f(x) ∩ f(y)| = p − i. Suppose f fixes no intersection. Then this trace is 0 for every i ≥ 1, and it equals N for i = 0.

Apply the linear map X ⊗ Y ↦ tr(X P Y Pᵀ) to (∗):

  N = Σ_i tr(A_i P A_i Pᵀ)/v_i = N Σ_k tr(E_k P E_k Pᵀ)/m_k = N Σ_k ‖E_k P E_k‖²_F / m_k.

The k = 0 term is 1, because P𝟙 = 𝟙. So E_k P E_k = 0 for every k ≥ 1: P maps each V_k into V_k^⊥.

Take k = p. P is invertible and fixes V_0, and P V_p ⊥ V_p and P V_p ⊥ V_0 (since P V_p ⊥ P V_0 = V_0). Hence m_p ≤ N − 1 − m_p. But m_p = C(r,p) − C(r,p−1), and 2m_p ≥ N exactly when C(r,p) ≥ 2C(r,p−1), that is (r−p+1)/p ≥ 2, that is r ≥ 3p − 1. This contradiction proves the theorem for r ≥ 3p − 1.

For the complement range, x ↦ [r]∖x maps [r]^(p) onto [r]^(r−p) and changes every intersection size by the same amount (|x̄ ∩ ȳ| = r − 2p + |x ∩ y|). So the property for (r,p) is equivalent to the property for (r, r−p). ∎

The argument shows more: for every non-fixing permutation, each V_k (k ≥ 1) is mapped orthogonally to itself. For example, with k = 1 this forces |f(S_a) ∩ S_b| = (p/r)·C(r−1,p−1) for all points a, b, where S_a is the family of sets containing a. When that number is not an integer, as at (7,3), we get a contradiction directly.

## Proof of Theorem B (certificates)

Set W_kl = tr(E_k P E_l Pᵀ) = ‖E_k P E_l‖²_F ≥ 0. Then:

- each row sum Σ_l W_kl and each column sum is m_k;
- W_00 = 1, W_0l = W_k0 = 0 for k, l ≥ 1, and W_kk = 0 for k ≥ 1 (from the proof above);
- since A_i = Σ_k P_i(k) E_k, each relation i ≥ 1 gives Σ_{k≠l, k,l≥1} W_kl P_i(k) P_i(l) = −v_i².

For each (r,p) with 2p ≤ r ≤ 3p − 2 and p ≤ 8, `check.py` runs an exact rational phase-one simplex on this linear system. It gets a positive optimum, so the system is infeasible. It then extracts the Farkas vector y and verifies yᵀA ≤ 0 and yᵀb > 0 exactly. That certificate shows no such W exists, so no non-fixing bijection exists. ∎

## Checks

- `check.py` (output in `check_output.txt`):
  1. A direct backtracking search finds no non-fixing bijection for (4,2), (5,2), (6,2), (6,3), (7,3). This confirms Theorems A and B independently on small cases. The same search, allowed to drop injectivity, does find non-fixing functions for (4,2) and (6,3), so the search code itself works.
  2. Exact certificates are verified for all 28 middle-band pairs with p ≤ 8.
- `lp_failures_p_le_12.log`: the same certificate search for p ≤ 12, listing where the relaxation is feasible.
- **Lean.** Theorems A and B and the Corollary are proved in full in `PSubsets.lean`; see the last section.

## Status and prior art

A search on 2026-12-26 (web, arXiv, GitHub code search, the open-problem catalogue) found no answer. Gruslys's own bound is r ≥ cp². Theorem A improves it to r ≥ 3p − 1, with a different spectral argument. The full question ("all pairs?") stays open for min(p, r − p) ≥ 9 in the band 2p ≤ r ≤ 3p − 2.

## Lean check

File: [PSubsets.lean](PSubsets.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean PSubsets.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** everything claimed. `theoremA`, `theoremB` and `corollary` are the three results, for actual bijections of p-subsets.
- **Assumed:** nothing beyond Mathlib. The eigenspaces, eigenvalues and multiplicities of the Johnson scheme are proved in the file, and the 28 certificates are checked in Lean's kernel.
- **By hand only:** nothing in the results. The list of pairs where the method fails is a computation.
