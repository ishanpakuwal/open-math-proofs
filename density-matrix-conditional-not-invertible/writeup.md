# When does a density matrix's conditional determine the joint? The Warmuth–Kuzmin conjecture is false, and here is the exact answer

**AI-assisted proof (Claude)**

## The conjecture

M. K. Warmuth and D. Kuzmin, "Bayesian generalized probability calculus for density matrices", Machine Learning 78 (2010) 63–101 (arXiv 0901.1273). For a positive definite joint density matrix ρ on A ⊗ B, with marginal ρ_B = tr_A ρ, the conditional is the Cerf–Adami operator

  C(ρ) = D(A|B) = exp(log ρ − I_A ⊗ log ρ_B).

Classically (diagonal ρ) many joints share one conditional. The paper states (Sec. 4 and Sec. 7):

> "we conjecture that in the non-decoupled case, the mapping between D(A,B) and D(A|B) is invertible … we conjecture that for all non-decoupled joints D(A,B) there is a one-to-one mapping to the conditionals D(A|B)."

and, in the same places, that "the EM-like algorithm given in Section [on conditionals] converges to D(B), s.t. D(A,B) = D(A|B) ⊙ (I_A ⊗ D(B))", starting from W_0 = I_B/n_B with W_{t+1} ∝ tr_A(D(A|B) ⊙ (I_A ⊗ W_t)).

Here "non-decoupled" means that ρ has no eigenbasis of product form W_A ⊗ W_B. The paper identifies this with tr C(ρ) < n_B (its Lemma on decoupled joints). The short version ("A Bayesian Probability Calculus for Density Matrices", arXiv 1408.3100) states it for non-separable joints:

> "we conjecture, based on some numerical experiments, that for non-separable generalized joints D(A, B) this inverse is in fact unique. There appears to be an EM-like algorithm that converges to D(B) and then D(A, B) is computed as D(A|B) D(B)".

## Results

**Theorem 1 (the conjecture is false in general under every reading).** There are positive definite joints with n_A = 2, n_B = 3 that are entangled, satisfy tr C < n_B (so log ρ and I ⊗ log ρ_B do not commute), and are not decoupled, yet form a one-parameter family with the same conditional. In particular the claim that the EM-like algorithm recovers D(B) from D(A|B) is also false: the family has one conditional but different marginals ρ_B = t ⊕ (1 − t) tr_A K, so no procedure that sees only D(A|B) can return the right D(B) for all of them.

**Theorem 2 (exact characterisation).** Let ρ be positive definite. Another positive definite ρ' ≠ ρ with C(ρ') = C(ρ) exists if and only if B splits as B = ⊕_j b_j^L ⊗ b_j^R with

  ρ = ⊕_j q_j ρ_j ⊗ τ_j,  ρ_j a state on A ⊗ b_j^L, τ_j a state on b_j^R,

with at least two blocks or some dim b_j^R ≥ 2. The joints sharing C(ρ) form a convex set, and each of them is obtained from ρ by changing the weights q_j and the states τ_j in some such decomposition (which may depend on the pair).

**Corollary.** If n_B = 2, every entangled positive definite joint is determined by its conditional, so the 1408.3100 version holds for n_B = 2. It fails from n_B = 3 on (Theorem 1). The Machine Learning version fails already at n_A = n_B = 2 for separable joints: ρ = q ρ_1 ⊗ |0⟩⟨0| + (1 − q) ρ_2 ⊗ |1⟩⟨1| with non-commuting ρ_1, ρ_2 is not decoupled, yet its conditional ρ_1 ⊗ |0⟩⟨0| + ρ_2 ⊗ |1⟩⟨1| does not depend on q.

**Side remark.** The same example has tr C = n_B = 2 without being decoupled, so the "only if" half of the paper's Lemma (tr C = n_B iff decoupled) is also false. Equality holds exactly when ρ commutes with I ⊗ ρ_B, which is weaker than having a product eigenbasis.

## Proofs

**Theorem 1.** Split B = span{b0} ⊕ span{b1, b2}. Let J1 be a positive definite state on A, and K a positive definite entangled state on A ⊗ span{b1, b2}. For 0 < t < 1 set

  ρ_t = t J1 ⊗ |b0⟩⟨b0| ⊕ (1 − t) K.

All of log ρ_t, ρ_B and log ρ_B are block diagonal for A ⊗ b0 ⊕ A ⊗ span{b1, b2}. Then log ρ_t = (log t + log J1) ⊕ (log(1 − t) + log K), and log (ρ_t)_B = log t ⊕ (log(1 − t) + log tr_A K), so

  C(ρ_t) = J1 ⊗ |b0⟩⟨b0| ⊕ exp(log K − I ⊗ log tr_A K),

which is independent of t. ρ_t is entangled because K is. Write H = log ρ_t and H' = −I ⊗ log (ρ_t)_B. By the Golden–Thompson inequality, tr C = tr e^{H+H'} ≤ tr e^H e^{H'} = tr ρ_t (I ⊗ (ρ_t)_B^{-1}) = tr (ρ_t)_B (ρ_t)_B^{-1} = n_B, with equality if and only if H and H' commute (the equality case of Golden–Thompson for Hermitian matrices; see S. So, "Equality cases in matrix exponential inequalities", SIAM J. Matrix Anal. Appl. 13 (1992) 1154–1158). H and H' commute exactly when ρ_t commutes with I ⊗ (ρ_t)_B, since each is a function of the other. So tr C < n_B as soon as ρ_t does not commute with I ⊗ (ρ_t)_B, which holds on the K block for a generic entangled K, and for the concrete K of the Lean file (entry computation). `scripts/cex.py` checks a concrete K (a Bell state mixed with a random state): tr C = 2.9946 < 3, the minimal partial-transpose eigenvalue is −0.29, and C(ρ_0.2) − C(ρ_0.8) = 3·10^-15, while the joints differ by 0.74.

**Theorem 2.** Fix C = C(ρ) and, for positive definite trace-one σ, let

  G(σ) = Tr σ log C + S(σ) − S(σ_B) = Tr σ log C + S(A|B)_σ.

(a) G is concave, because the conditional entropy is concave (Lieb–Ruskai; equivalent to strong subadditivity).

(b) The derivative of G at σ, on trace-zero directions, is log C − log σ + I ⊗ log σ_B, up to a multiple of I. So any σ with C(σ) = C is a critical point, hence a global maximiser, and G(σ) = Tr σ(log σ − I⊗log σ_B) − Tr σ log σ + Tr σ_B log σ_B = 0. Conversely, a positive definite maximiser has log σ − I⊗log σ_B = log C + cI, so G(σ) = −c, and maximality forces c = 0, that is, C(σ) = C. So {σ > 0 : C(σ) = C} is the set of positive definite maximisers of a concave function, which is convex.

(c) Let ρ' ≠ ρ both have conditional C. G vanishes on the segment between them, and Tr σ log C is linear, so S(A|B) is affine on it. For ω = ½|0⟩⟨0|_X ⊗ ρ + ½|1⟩⟨1|_X ⊗ ρ', affinity at the midpoint reads S(A|B)_ω = S(A|BX)_ω, that is, I(A:X|B)_ω = 0. By the equality case of strong subadditivity (Hayden–Jozsa–Petz–Winter, CMP 246 (2004) 359), B = ⊕_j b_j^L ⊗ b_j^R and ω = ⊕_j p_j ω_{A b_j^L} ⊗ ω_{b_j^R X}. Conditioning on X = 0 and X = 1 gives ρ = ⊕ q_j ρ_j ⊗ τ_j and ρ' = ⊕ q'_j ρ_j ⊗ τ'_j with the same ρ_j = ω_{A b_j^L}. If there were one block with trivial b^R, then ρ = ρ' = ρ_1, a contradiction. So the decomposition is non-trivial.

(d) Conversely, for ρ = ⊕ q_j ρ_j ⊗ τ_j (all factors positive definite),

  log ρ − I ⊗ log ρ_B = ⊕_j (log ρ_j − I_A ⊗ log (ρ_j)_{b_j^L}) ⊗ I_{b_j^R},

because the log q_j and log τ_j terms cancel. So any change of the q_j or τ_j keeps C. With two or more blocks, change the q_j; with dim b_j^R ≥ 2, change τ_j. Either way ρ' ≠ ρ. ∎

**Corollary.** With n_B = 2, a non-trivial split is either two one-dimensional blocks (then ρ = ⊕ q_j ρ_j ⊗ |j⟩⟨j| is separable) or one block with b^L trivial (then ρ = ρ_A ⊗ τ is a product). Neither is entangled.

## Lean

Lean 4.36.0 with Mathlib v4.36.0; each file compiles on its own with `lake env lean <file>` inside a Mathlib checkout. Standard axioms only (propext, Classical.choice, Quot.sound).

- lean/ConditionalNotInvertible.lean, `WK.main`: two distinct full-rank density matrices ρ_{1/2}, ρ_{1/4} on C² ⊗ C³ (positive semidefinite, trace one, invertible), both entangled (not a finite sum of products of positive semidefinite matrices; the Peres criterion `WK.peres` is proved in the file and an explicit witness vector is used), neither commuting with I ⊗ ρ_B, with equal conditionals exp(log ρ − I ⊗ log ρ_B). `WK.cond_indep` gives the same for the whole family ρ_t, 0 < t < 1, for any J1, K of that shape. Here J1 = I/2 and K = diag(0.1, 0.1, 0.3, 0.1) + 0.2 v v* with v = e_00 + e_11.
- lean/ConditionalSplits.lean, the easy half of Theorem 2 in its two basic cases, for arbitrary finite dimensions: `WKG.cond_split_indep` (a direct-sum split B = B1 ⊕ B2: the conditional of q ρ1 ⊕ (1 − q) ρ2 does not depend on q) and `WKG.cond_product` / `WKG.cond_product_indep` (a product factor: on A ⊗ L ⊗ R the conditional of X ⊗ τ is C(X) ⊗ I, whatever τ is; this uses `WKG.log_kronecker`, log(M ⊗ N) = log M ⊗ I + I ⊗ log N).

By hand only: the general decomposition ⊕_j q_j ρ_j ⊗ τ_j in part (d) (it combines the two proved cases), the hard half of Theorem 2 (parts (a) to (c), which rest on Lieb–Ruskai and Hayden–Jozsa–Petz–Winter), the Corollary, the 2 × 2 separable example, and the step from "does not commute" to tr C < n_B (Golden–Thompson equality case).

## Checks and status

`scripts/cex.py` (Theorem 1) and `scripts/chk2.py` (the separable n_B = 2 example, and a one-block example with dim b^R = 2) verify the statements numerically at machine precision. In parts (a) and (c), Theorem 2 rests on Lieb–Ruskai concavity and the Hayden–Jozsa–Petz–Winter structure theorem, both cited, not reproved.

## Earlier claims

- We found no earlier answer to the invertibility conjecture (searched 1 January 2027).
- Cerf and Adami (quant-ph/9710001) introduced the conditional amplitude operator. Leifer–Spekkens (arXiv 1107.5849) and Leifer–Poulin discuss it. *Density Operator Expectation Maximization* (arXiv 2507.22786, 2025) mentions the Warmuth–Kuzmin EM-like algorithm as conjectured and not supported by correctness guarantees. None of these treats whether the conditional determines the joint.
- Searched: all 44 OpenAlex citers of the two versions (Machine Learning 2010 and arXiv 1408.3100), with the arXiv texts of the recent ones checked; GitHub issue, README and code searches (both arXiv ids, the authors, "conditional amplitude operator", "conditional density operator", "conditional density matrix"); the public collections of AI-written results we know of; Z. He's preprint index; DataCite; a web search of the conjecture's wording.

## Rerunning the checks

`python3 scripts/cex.py` (Theorem 1) and `python3 scripts/chk2.py` (the n\_B = 2 examples); both need numpy and scipy.
