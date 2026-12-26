# The limit of the permutation-mixture permanent (Liang–Han, Remark 2.7)

**AI-assisted proof (Claude)**

## Source

Yiguo Liang and Yanjun Han, *Sharp mean-field analysis of permutation mixtures and permutation-invariant decisions*, arXiv 2509.12584 (v1 Sept 2025, v2). Lemma 2.6 proves, for a symmetric doubly stochastic n×n matrix A with strictly positive entries,

    liminf_{m→∞} (mn)^{mn}/(mn)! · Perm(A ⊗ J_m/m) ≥ ∏_{k=2}^n (1 − λ_k(A)²)^{−1/2},

and Remark 2.7 says: "We conjecture that this is also the limit as m → ∞, although establishing it would require a more delicate saddle-point analysis." (Catalog: 10m-u/open-problems-catalog Q1007, status open, literature check 6 Oct 2026.)

## Theorem

Let A be an n×n doubly stochastic matrix (n ≥ 2) with strictly positive entries. Then

    lim_{m→∞} (mn)^{mn}/(mn)! · Perm(A ⊗ J_m/m) = ∏_{k=2}^n (1 − σ_k(A)²)^{−1/2},

where 1 = σ_1 > σ_2 ≥ … ≥ σ_n are the singular values of A. For symmetric A, σ_k = |λ_k|, so this is exactly the conjectured limit. Symmetry is not needed.

Consequence: in the paper's Theorem 1.5, 1 + χ²(P_mn ‖ Q_mn) converges, and its limit equals the first lower bound there.

## Proof

**Step 1 (contingency tables).** The paper's identity (33), after cancelling the multinomials, says

    Perm(A ⊗ J_m/m) = (m!)^{2n} m^{−mn} Σ_{X∈T_m} ∏_{i,j} A_ij^{X_ij} / X_ij!,

where T_m is the set of nonnegative integer n×n tables with all row and column sums equal to m. (This is the paper's own step; check.py also confirms it against brute-force permanents for n=2, m=3 and n=3, m=2.)

**Step 2 (Poissonization).** Let K have independent entries K_ij ~ Poisson(m A_ij). For a table X with total mn,

    P(K = X) = ∏ e^{−mA_ij} (mA_ij)^{X_ij}/X_ij! = e^{−mn} m^{mn} ∏ A_ij^{X_ij}/X_ij!,

since Σ_ij A_ij = n. So the sum in Step 1 equals e^{mn} m^{−mn} P(K ∈ T_m). Write K = Z^{(1)} + … + Z^{(m)}, where the Z^{(t)} are iid matrices with independent Poisson(A_ij) entries. Let Y^{(t)} ∈ Z^{2n} be the vector of row sums and column sums of Z^{(t)}, and S_m = Y^{(1)} + … + Y^{(m)}. Then K ∈ T_m exactly when S_m = m·𝟙, where 𝟙 is the all-ones vector in Z^{2n}. Hence

    (mn)^{mn}/(mn)! · Perm(A ⊗ J_m/m) = [(mn)^{mn}/(mn)!] · (m!)^{2n} m^{−2mn} e^{mn} · P(S_m = m𝟙).      (★)

**Step 3 (the step distribution).** Write Y = (R, C). Since A has unit row and column sums, E Y = 𝟙. The covariances are Cov(R_i, R_k) = δ_ik Σ_j A_ij = δ_ik, Cov(C_j, C_l) = δ_jl, and Cov(R_i, C_j) = Var(Z_ij) = A_ij. So

    Σ = Cov(Y) = [[I, A], [Aᵀ, I]].

Y has exponential moments of every order. Y always lies in the hyperplane H = {(r, c) : Σ r_i = Σ c_j}, and so does the mean 𝟙.

*Lattice.* Let L = Z^{2n} ∩ H, a lattice of rank d = 2n − 1. The support of Y contains 0 (Z = 0) and e_i + f_j for every i, j (Z = the matrix unit E_ij), since every A_ij > 0. These vectors generate L: for (r, c) ∈ L,

    (r, c) = Σ_i r_i (e_i + f_1) + Σ_j c_j (e_1 + f_j) − (Σ_i r_i)(e_1 + f_1).

So no translate of a proper sublattice of L contains the support of Y: L is the minimal lattice of Y. Its covolume in H is ‖w‖ = √(2n), where w = (1,…,1,−1,…,−1) is the primitive integer normal of H (for a primitive integer vector w, the lattice Z^N ∩ w^⊥ has covolume ‖w‖).

*Covariance on H.* With A = UΣ_AVᵀ (singular value decomposition), the vectors (u_k, ±v_k)/√2 are eigenvectors of Σ with eigenvalues 1 ± σ_k. For k = 1, u_1 = v_1 = 𝟙/√n and σ_1 = 1. That gives eigenvalue 0 on w (the normal of H) and eigenvalue 2 on (𝟙, 𝟙). Since A is positive, A Aᵀ is a positive matrix with Perron root 1, so σ_k < 1 for k ≥ 2 (Perron–Frobenius). Hence Σ restricted to H is positive definite, with determinant

    det(Σ|_H) = 2 ∏_{k=2}^n (1 − σ_k)(1 + σ_k) = 2 ∏_{k=2}^n (1 − σ_k²).

**Step 4 (local limit theorem).** By the local central limit theorem for sums of iid lattice vectors with finite second moments and minimal lattice L (for example Bhattacharya and Rao, *Normal Approximation and Asymptotic Expansions*, Theorem 22.1, or Spitzer, *Principles of Random Walk*, P7.9, applied in coordinates of L ≅ Z^d),

    sup_{x ∈ m𝟙 + L} | m^{d/2} P(S_m = x) − covol(L) · φ_{Σ|_H}((x − m𝟙)/√m) | → 0,

where φ_{Σ|_H} is the centred Gaussian density on H (d-dimensional Lebesgue measure) with covariance Σ|_H. At x = m𝟙:

    P(S_m = m𝟙) = (1 + o(1)) · √(2n) / [ (2πm)^{(2n−1)/2} · √(2 ∏_{k≥2}(1 − σ_k²)) ].

**Step 5 (Stirling).** By Stirling's formula, (mn)^{mn}/(mn)! = (1 + o(1)) e^{mn}/√(2πmn) and (m!)^{2n} m^{−2mn} = (1 + o(1)) (2πm)^n e^{−2mn}. Together with the factor e^{mn} in (★), the exponentials cancel (e^{mn} · e^{−2mn} · e^{mn} = 1), so the prefactor in (★) is (1 + o(1)) (2πm)^{n−1/2} n^{−1/2}. Multiplying by Step 4,

    (mn)^{mn}/(mn)! · Perm(A ⊗ J_m/m) = (1 + o(1)) · (2πm)^{n−1/2} n^{−1/2} · √(2n) / [ (2πm)^{n−1/2} √2 ∏_{k≥2}(1 − σ_k²)^{1/2} ]
                                    → ∏_{k=2}^n (1 − σ_k²)^{−1/2}. ∎

## Remarks

- The proof replaces the paper's saddle-point sum over a window around mA with an exact identity: the table sum is a Poisson probability, which is a point probability of an iid sum. The local CLT then supplies both directions at once.
- The same argument gives an O(1/m) rate under the Edgeworth expansion of the local CLT. The numerics below show a correction of roughly c/m.

## Checks (numerical, not part of the proof)

check.py computes the left side exactly with the Step 1 table sum (in 40-digit mpmath), after checking that formula against brute-force permanents.

- A = [[0.7,0.3],[0.3,0.7]], target 1.0910895: m = 10, 100, 1000, 4000 give 1.09670, 1.09161, 1.091141, 1.091102.
- A = 3×3 symmetric [[0.5,0.3,0.2],[0.3,0.4,0.3],[0.2,0.3,0.5]], target 1.0535659: m = 5, 10, 20, 40 give 1.05805, 1.05570, 1.05461, 1.05408.
- check_nonsym.py, non-symmetric A = [[0.5,0.2,0.3],[0.1,0.5,0.4],[0.4,0.3,0.3]], target with singular values 1.0782650: m = 10, 20, 40 give 1.07969, 1.07899, 1.07863.

The gaps shrink by about half when m doubles, as an O(1/m) correction predicts.

Lean: see "Lean check" at the end.

## Earlier answers

Searched 2026-12-26: GitHub code search (arXiv id, title, "permutation mixture"), the swarm repos sparklesviii23/solved-conjectures and 1337isnot1337/solved-conjectures, and the web. Nothing found that settles Remark 2.7. The catalog listed it as open on 6 Oct 2026. The arXiv listing has v2 as the latest version. The published Annals of Statistics paper by Han and Niles-Weed (arXiv 2408.09341) is the earlier, different work. Deleted Zenodo records could not be searched by content.

## Lean check

File: [PermanentLimit.lean](PermanentLimit.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean PermanentLimit.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** the whole result. `conjecture_2_7` is the conjecture for symmetric A, in terms of the eigenvalues of A. `permanent_limit` is the version for every doubly stochastic A with positive entries (size at least 2), in terms of singular values.
- **Assumed:** Nothing beyond Mathlib. The local limit theorem used above is not assumed: the Lean proof writes the point probability as an integral over a torus and uses dominated convergence and the Gaussian integral.
- **By hand only:** nothing in the theorem.
