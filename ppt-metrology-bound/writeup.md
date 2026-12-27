# How useful can undistillable entanglement be for measurement?

**AI-assisted proof (Claude)**

## The question

Two parties each hold a qubit and a further system of dimension d (the "shield"). They use a shared state ρ to estimate a small angle θ in exp(-iθH), where H = σ_z⊗1 + 1⊗σ_z acts on the two qubits. The best precision is set by the quantum Fisher information F(ρ): larger F means a more precise estimate. Separable states reach at most F = 8, and no state exceeds 16.

States with a positive partial transpose (PPT) are either separable or bound entangled, that is, entangled but not distillable. Pál, Tóth, Bene and Vértesi ("Bound entangled singlet-like states for quantum metrology", arXiv:2002.12409, Phys. Rev. Research 3, 023101, 2021) gave PPT states with

F = 16√d/(1+√d),

and Conjecture 1 of that paper says that this is the maximum over all PPT states of 2d × 2d systems.

## What is proved here

Let F_d = 16√d/(1+√d).

1. **The conjecture holds for every PPT state that commutes with σ_z⊗σ_z.** These are the states with no coherence between the even qubit sector (00, 11) and the odd one (01, 10). They include states that reach F_d.
2. **For every PPT state**, F ≤ 16(1 − m/√d), where m = √((1+2/√d)²+3) − (1+2/√d).
3. **The value F_d is reached for every d ≥ 1**, by an explicit PPT state of the kind in 1.

| d | conjectured maximum (reached) | proved limit for all PPT states |
|---|---|---|
| 2 | 9.3726 | 9.6977 |
| 3 | 10.1436 | 10.3665 |
| 4 | 10.6667 | 10.8340 |
| 10 | 12.1560 | 12.2172 |
| 100 | 14.5455 | 14.5486 |

So the true maximum over PPT states lies between these columns. The gap is about 4/d^(3/2) for large d, and the maximum is 16(1 − 1/√d + 1/d) up to an error of order d^(-3/2). In words: bound entangled states approach the absolute limit 16, and they do so exactly at the rate the authors conjectured, 16/√d to leading order.

**What is still open:** the exact conjecture for PPT states that do have coherence between the even and odd sectors. The gap is at most 3.5% for d = 2. For d = 1 a PPT state is separable, so the conjectured value 8 is already known there and is better than the limit in 2.

The proof only uses the shield dimension of one party. If the shields have dimensions d_A and d_B, the limits hold with d = d_B, and by exchanging the parties also with d = d_A.

This is a statement about quantum theory: it limits what any such state can do in this estimation task. It is not an experimental result.

## Proof

Write the qubit blocks of ρ as ρ_{00,00}, ρ_{00,11} and so on; each acts on the shields. Let C = ρ_{00,11}, let p be the weight of the even sector and q = 1 − p the weight of the odd one. Let L be the symmetric logarithmic derivative: Lρ + ρL = 2i(ρH − Hρ) and F = tr ρL².

**Step 1: a limit from any decomposition.** Let ρ = ΨΨ† and let K be Hermitian. Put X = HΨ − ΨK. Then 0 ≤ ‖LΨ + 2iX‖² = −F + 4‖X‖², so F ≤ 4‖HΨ − ΨK‖². To see the equality, note that the terms with K cancel because tr(Ψ†LΨK) appears once with each sign, and the rest is the equation for L multiplied by L and traced. Take the columns ψ_k of Ψ and K diagonal with entries 2κ_k. With A_k, D_k, O_k the weights of ψ_k in 00, in 11 and in the odd sector,

F ≤ 16 Σ_k [ (1−κ_k)²A_k + (1+κ_k)²D_k + κ_k²O_k ].   (1)

**Step 2: what a positive partial transpose gives.** For every contraction V on the shields,

2 Re tr(VC) ≤ √d · q.   (2)

Let Γ be the partial transpose on Bob. In ρ^Γ the block C moves to the position between 01 and 10. Since ρ^Γ ≥ 0, for every real c we have 2c Re tr(VC) ≤ c² tr(V^Γ (ρ_{01,01})^Γ V^Γ†) + tr ρ_{10,10}. The key estimate is tr(V^Γ σ^Γ V^Γ†) ≤ d tr σ for every σ ≥ 0. It is enough to take σ = xx†. Written out, the trace is Σ u_b(a,j;j') · conj u_b(a,j';j), summed over a, b, j, j', where u_b(·;j') = V(x(·,j')⊗e_b). By the inequality between arithmetic and geometric means it is at most Σ_b Σ_j' ‖V(x(·,j')⊗e_b)‖² ≤ d‖x‖². Now take c = 1/√d.

**Step 3: a good decomposition.** Let a and b be the 00 and 11 rows of Ψ, so C = ab†. For every δ > 0 there are an orthonormal basis e_k of the auxiliary space and a contraction V with

Σ_k ‖a e_k‖ ‖b e_k‖ ≤ Re tr(VC) + δ.   (3)

This is the Fuchs–Caves measurement for the fidelity. In outline: with A' = a†a + ε and B' = b†b + ε there is Λ > 0 with ΛA'Λ = B'. Take the eigenbasis of Λ and V = bΛ⁻¹A'⁻¹a†, and let ε → 0. In this basis (3) and (2) give

Σ_k 2√(A_kD_k) ≤ √d · q + 2δ.   (4)

**Step 4: states that commute with σ_z⊗σ_z.** Here ρ = ρ_even + ρ_odd. Use the basis of step 3 for the even part, and separate vectors for the odd part with κ = 0; they contribute nothing to (1). For the even vectors take κ_k = (A_k−D_k)/(A_k+D_k). Then the term in (1) is 4A_kD_k/(A_k+D_k), which is at most A_k+D_k and at most 2√(A_kD_k). So F ≤ 16p and, by (4), F ≤ 16√d·q. Since p + q = 1, adding √d times the first to the second gives F(1+√d) ≤ 16√d.

**Step 5: all PPT states.** Take κ_k = (A_k−D_k)/n_k with n_k = A_k+D_k+O_k. Let μ ≥ 0, m = μ√d and t ≥ max(1−μ, (1+m)²/4, m). For each k,

[term k of (1)] ≤ t·n_k − m·O_k + 2μ√(A_kD_k).   (5)

To check it, scale to n_k = 1 and put x = A_k+D_k and s = 2√(A_kD_k) ≤ x. The claim is x − x² + s² + m(1−x) − μs ≤ t. Since s² ≤ sx, the left side is at most x − x² + m(1−x) + s(x−μ). If x ≤ μ, this is at most (1−x)(x+m) ≤ (1+m)²/4. If x ≥ μ, put s = x to get x(1−μ) + m(1−x) ≤ max(1−μ, m). Summing (5) and using (4) gives F ≤ 16t. The best choice solves (1+m)²/4 = 1 − m/√d, which gives the m in statement 2.

**Step 6: states that reach F_d.** Let p = √d/(1+√d), q = 1/(1+√d), with indices modulo d, and

ρ = p/(2d²) Σ_{i,j} |v_ij⟩⟨v_ij| + q/(2d²) Σ_m |w_m⟩⟨w_m| + q/(2d) Σ_m |10,mm⟩⟨10,mm|,

where v_ij = |00,ij⟩ + |11,j(i+j)⟩ and w_m = Σ_i |01,i(m−i)⟩. The partial transpose is diagonal on the even sector, and on the odd sector it is a positive multiple of Σ_m |y_m⟩⟨y_m| with y_m = |10,mm⟩ + d^(-1/2) Σ_i |01,i(i+m)⟩. Its Fisher information is 16p = F_d. States of this kind are due to Pál, Tóth, Bene and Vértesi. The version for every d with sums and differences modulo d was given by Ma and Zhang (see "Earlier work").

## What Lean checks

`PPTMetrology.lean` (Lean 4.36.0, Mathlib v4.36.0) proves all three statements in full. It compiles without `sorry` and uses only the standard axioms (propext, Classical.choice, Quot.sound).

- `qfi_symmetric`: statement 1.
- `qfi_general`: statement 2.
- `attained`: statement 3, for every finite abelian group of order d.
- `exists_sld`: every state has a symmetric logarithmic derivative, so the first two statements apply to every PPT state.

In the file the Fisher information is defined as tr ρL² for a symmetric logarithmic derivative L. Statements 1 and 2 hold for every choice of L. The shields may have any finite dimensions, and d is Bob's. The large-d expansion and the version with d_A are not in the Lean file.

`check.py` is an independent numerical check: the states of step 6 for d = 1 to 5, and random PPT states near them for d = 1, 2, 3 against both limits. The output is in `check_output.txt`. In a separate numerical search over PPT states (1,451 starts for d = 2), nothing exceeded the conjectured value.

## Earlier work

Searched on 26 December 2026: arXiv, GitHub, DataCite (which includes deleted Zenodo records) and the web. No proof or disproof of Conjecture 1 was found, in whole or in part. The paper itself, version 4, gives arguments for the conjecture, not a proof.

Related: Haobo Ma and Wenlin Zhang (the-omega-institute/trureturing on GitHub, issues 25511 and 29299, November 2026) settled a different question from the same paper, whether the second family of states exists for every d. They state that the global maximum, Conjecture 1, is not covered by their work. The states in step 6 are the ones they use for every d.
