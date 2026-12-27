# The quantum trace formulae of the hyperbolic Ruijsenaars–Schneider model

**AI-assisted proof (Claude)**

## The question

The hyperbolic Ruijsenaars–Schneider model describes N relativistic particles on a line that can be solved exactly. Its conserved quantities are classically the traces of powers of one N × N matrix L. In the quantum theory the entries of L are difference operators that do not commute, and it is not obvious what should replace "trace of a power".

G. Arutyunov, R. Klabbers and E. Olivucci, *Quantum trace formulae for the integrals of the hyperbolic Ruijsenaars–Schneider model*, JHEP 05 (2019) 069, [arXiv:1902.06755](https://arxiv.org/abs/1902.06755), conjectured an answer. Their abstract begins "We conjecture the quantum analogues of the classical trace formulae for the integrals of motion". The formulas were found by explicit computation for small numbers of particles.

**Notation.** Coordinates Q_1, …, Q_N, constants q and ω, and T_j the shift Q_j → q Q_j (the paper's ⊤_j). Then

    L = Σ_{i,j} (Q_i − ωQ_i)/(Q_i − ωQ_j) · b_j T_j · E_ij ,     b_j = Π_{a≠j} (ωQ_j − Q_a)/(Q_j − Q_a)          (3.28)

    I_k^± = Tr_12 ( C^{t2} L_1 X^± L_1 X^± ⋯ X^± L_1 ),   k factors L_1                                        (3.32)

    X^+ = 1 + (1−q) Σ_{i,j} Q_i/(Q_i − qQ_j) E_ij ⊗ (E_ij − E_jj)                                              (3.33)

    X^- = 1 + (1−q) Σ_{i,j} [ Q_j/(Q_i − qQ_j) E_ij ⊗ (E_ij − E_jj) + (1/q)(E_ii − E_ij) ⊗ E_jj ]              (3.34)

    S_k = ω^{k(k−1)/2} Σ_{|J|=k} Π_{i∈J, j∉J} (ωQ_i − Q_j)/(Q_i − Q_j) · Π_{i∈J} T_i                            (3.35)

The S_k are the Macdonald operators. The conjecture (3.38), (3.39) is that each I_k^± is an explicit determinant in S_1, …, S_k with the q-numbers [k]_{q^{±1}} in the first column, and conversely.

## The result

**Theorem.** For every number of particles N and every k ≥ 1, as an identity of operators and with the factors in this order,

    [k]_q S_k     = Σ_{m=1}^{k} (−1)^{m−1} S_{k−m} I_m^+ ,
    [k]_{1/q} S_k = Σ_{m=1}^{k} (−1)^{m−1} S_{k−m} I_m^- .

This needs only q ≠ 0, 1 and ω ≠ 1, and nothing about the S_k commuting.

**Corollary.** The S_k commute with each other, a known theorem of Ruijsenaars (1987) and Macdonald, which the Lean file also proves (`S_comm`). With it, the theorem gives the determinant formulas (3.38) and (3.39) for both signs, all N and all k, and each of the families I_k^+ and I_k^- commutes.

This is a statement about a model of mathematical physics. It confirms that the proposed formulas for its conserved quantities are correct. It is not a new prediction about nature.

## The proof

**1. Row vectors.** Since C^{t2} is a rank-one projection onto Σ_j e_j ⊗ e_j up to scale, I_m^± = Σ_a W_m[a,a], where W_1[a,d] = L_{da} and W_{m+1} = W_m X^± L_1. For the plus family write W_{m+1} = Φ(W_m). The matrix X^+ changes only the entries W[c,c]:

    (W X^+)[c,c] = W[c,c] + (1−q) Σ_i (W[i,i] − W[i,c]) Q_i/(Q_i − qQ_c).

**2. The key closed form.** The W_m themselves are complicated: they contain repeated shifts such as T_1² T_2. The alternating sums

    U_k = Σ_{m=1}^{k} (−1)^{m−1} S_{k−m} W_m

are simple. Every repeated shift cancels, and

    U_k[a,d] = Σ_J s_J θ_J(a,d) T_J ,    sum over |J| = k with a ∈ J, and d = a or d ∉ J,

where s_J is the coefficient of T_J = Π_{i∈J} T_i in S_k and

    θ_J(a,d) = (1−ω)Q_d/(Q_d − ωQ_a) · Π_{i∈J, i≠a} (Q_a − ωQ_i)(Q_d − qQ_i) / ((Q_a − Q_i)(Q_d − ωQ_i)).

For d = a this is Π_{i∈J, i≠a} (Q_a − qQ_i)/(Q_a − Q_i).

**3. Induction.** By definition U_{k+1} = S_k W_1 − Φ(U_k). Insert the closed form and compare coefficients of T_J T_a for each J separately. With z_i = Q_i for i ∈ J, y = Q_d and x = T_J(Q_a), everything reduces to the partial fraction expansion

    Π_i (t − p z_i)/(t − z_i) = 1 + Σ_c (1−p) z_c/(t − z_c) · Π_{i≠c} (z_c − p z_i)/(z_c − z_i),

used at p = q, t = y and at p = ω, t = y, y/q, ωx/q. For d ∉ J the coefficient becomes a product containing Π_{i∈J} (ωx − ωq z_i)/(ωx − q z_i). If a ∈ J then x = q z_a and this product is zero, so no repeated shift survives. If a ∉ J it is exactly the coefficient of J ∪ {a} in U_{k+1}. For d ∈ J the coefficient vanishes by the case p = q, t = q z_d.

**4. Trace.** The expansion at t = 0, p = q gives Σ_{a∈J} Π_{i∈J, i≠a} (Q_a − qQ_i)/(Q_a − Q_i) = [k]_q for |J| = k. Hence Σ_a U_k[a,a] = [k]_q S_k, which is the first identity.

**5. The minus family.** Entry by entry, X^- = q^{-1}(X^+ − (1−q) C^{t2}), so W^-_{m+1} = q^{-1}(Φ(W^-_m) − (1−q) I^-_m W_1). By induction

    Σ_{m=1}^{k} (−1)^{m−1} S_{k−m} W^-_m = q^{-(k−1)} U_k ,

because 1 + (1/q − 1)[k]_{1/q} = q^{-k}. Taking the trace and using q^{-(k−1)} [k]\_q = [k]\_{1/q} gives the second identity.

**6. Determinants.** If the S_k commute, the recursion shows that every I_k is a polynomial in S_1, …, S_k, so all entries lie in one commutative algebra. Solving the triangular system by row and column operations gives (3.39) and (3.38).

## What Lean checks

`RuijsenaarsTrace.lean` (Lean 4.36.0, Mathlib v4.36.0) contains the whole argument, with only Lean's standard axioms. L, X^±, C^{t2}, the trace over the N² × N² matrices and S_k are defined as printed above.

- `newton_plus`, `newton_minus`: the theorem, with no unproved input.
- `S_comm`: the Macdonald operators S_k commute, for every N, k and l, with no hypothesis. This is the known theorem of Ruijsenaars (1987) and Macdonald, not a new result; the Lean proof is our own. Multiplying out S_k S_l and grouping the terms by A = J ∩ J' and U = J ∪ J', every factor except those between the two parts of B = U \ A depends only on A and U. What remains is the scalar identity `Mac.macdonald_identity`: for generic points x_i, i ∈ B,

      Σ_{|I|=r} Π_{i∈I, j∈B\I} φ(x_i, x_j) = Σ_{|I|=s} Π_{i∈I, j∈B\I} φ(x_i, x_j)   whenever r + s = |B|,

  with φ(a, b) = (ωa − b)(ωb − qa)/((a − b)(b − qa)). It is proved by induction on |B|: as a function of one point the sum is a constant plus simple poles, the poles at the other points cancel in pairs, and the constant and the remaining residues are the same identity for fewer points.
- `det_formulas`: (3.38) and (3.39) for both signs, multiplied through by [1][2]⋯[k] in (3.38), with no hypothesis. (`det_formulas_of_commute` is the same statement with the commutativity as a hypothesis, which `S_comm` then supplies.)
- `DetFormulas.commute`: each family then commutes.
- `rational`: the assumptions of the abstract model hold for rational functions of Q_1, …, Q_N over any field, with T_j the substitution Q_j → qQ_j.

`check.py` is an independent exact test in a prime field. It multiplies out (3.32) from the printed matrices and compares both identities for N = 1 to 4 and k up to 5. All cases agree (`check_output.txt`).

## What is not covered

- That the two families I^+ and I^- commute with each other also follows from the corollary, since all of them are polynomials in the S_k. It is not a separate Lean statement.
- The spin version of the model in [arXiv:2607.28043](https://arxiv.org/abs/2607.28043) (Arutyunov, Hardi, Klabbers, July 2026), whose Eq. (4.3) has the same determinant form, is not treated.
- The part of the 2019 paper with a spectral parameter is not treated.

## Earlier work

No earlier proof was found on 26 December 2026 (web and arXiv searches, GitHub issues, pull requests and code, DataCite). We read the arXiv version of the 2019 paper, not the journal version. The July 2026 paper above, by two of the same authors, uses the determinant formula again without giving a proof. Avan and Rollet ([arXiv:1106.3264](https://arxiv.org/abs/1106.3264)) construct commuting traces from a related dynamical algebra, but their text does not mention the Macdonald operators or Newton identities.
