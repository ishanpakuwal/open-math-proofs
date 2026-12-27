# Eigenvectors of a product of random matrices: the exact mean overlap

**AI-assisted proof (Claude)**

## The question

Z. Burda, B. J. Spisak and P. Vivo, *Eigenvector statistics of the product of Ginibre matrices*, Physical Review E 95, 022134 (2017), [arXiv:1610.09184](https://arxiv.org/abs/1610.09184), Section VI, Eq. (59).

A complex Ginibre matrix is an N × N matrix whose entries are independent complex Gaussian numbers. Products of such matrices model transfer through many random layers, for example in disordered wires, communication channels and dynamical systems. A product X = X_1 X_2 ⋯ X_m is not Hermitian, so its eigenvectors are not perpendicular. For an eigenvalue Λ_α with left eigenvector L and right eigenvector R, scaled so that L·R = 1, the **overlap** is

    O_αα = |L|² |R|² ≥ 1.

It equals 1 for perpendicular eigenvectors. The square root of O_αα is the factor by which a small disturbance of X can be amplified in the eigenvalue. The authors compute the mean overlap for N = 2 with any m, for m = 1 with any N, and for N = 3, m = 2. From these cases and simulations they conjecture, for all m and N,

    mean overlap = 1 + (m/2)(N − 1).

## The result

**The conjecture is true for every m ≥ 1 and N ≥ 1.**

This is an exact statement about a standard random matrix model used in physics. It is a mathematical result, not a new prediction about a particular physical system.

## Proof

**1. Triangular form (known, and used in the paper).** By the generalized Schur decomposition, each X_i can be written as U_{i−1} τ_i U_i† with unitary U_i and upper triangular τ_i. The overlap depends only on the τ_i. All entries of the τ_i on and above the diagonal are independent standard complex Gaussians, except for an extra weight |Δ(Λ)|² = ∏_{a<b} |Λ_a − Λ_b|², where Λ_k is the product over i of the k-th diagonal entries of the τ_i (Eqs. (17) to (27) of the paper). By symmetry it is enough to treat the first eigenvalue Λ_1. Its right eigenvector is (1, 0, …, 0), so the overlap is |ℓ|², where ℓ is the left eigenvector with first entry 1.

**2. Follow all cyclic shifts at once.** Let ℓ^(i) be the left eigenvector, with first entry 1, of the shifted product τ_i τ_{i+1} ⋯ τ_{i−1}. Let x_i be the first diagonal entry of τ_i. Then ℓ^(i) τ_i = x_i ℓ^(i+1), with indices taken modulo m. Add the matrix columns one at a time. In column k, with diagonal entries t_i and Λ_k = t_1 ⋯ t_m, this relation gives

    (Λ_1 − Λ_k) ℓ^(i)_k = Σ_{d=0}^{m−1} x_i ⋯ x_{i+d−1} · s_{i+d} · t_{i+d+1} ⋯ t_{i+m−1},

where s_j is the sum of the earlier entries of ℓ^(j) times the entries of τ_j above the diagonal in column k. Average over those Gaussian entries. The vector v with v_i = mean of |ℓ^(i)|², restricted to the first k entries, changes by the matrix

    1 + (1/|Λ_1 − Λ_k|²) Σ_d |t_{i+d+1} ⋯ t_{i+m−1}|² S^d,     (S v)_i = |x_i|² v_{i+1}.

S is a weighted cyclic shift. It satisfies S^m = |Λ_1|².

**3. The average over the other eigenvalues is a determinant.** Expand the weight |Δ(Λ_2, …, Λ_N)|² into powers of the Λ_k. Each column then contributes an average that is a polynomial in the **single** operator S. So all contributions commute, and the sum is a determinant with entries in the polynomial ring in S. It is tridiagonal. After removing factorials it obeys, with n = N − 1 and D_0 = 1, D_1 = S^m + 1 + H_1,

    D_n = (S^m + n^m + H_n) D_{n−1} − S^m (n−1)^m D_{n−2},     H_n = Σ_{d<m} n^{m−1−d} S^d.

**4. Closed form.** Define K_0 = 1 and K_n = n^m K_{n−1} + S^{m(n−1)+1} H_n. Since (n − S) H_n = n^m − S^m, induction gives

    D_n = (n + 1 − S) K_n + S^{mn+1},   D_n = n^m D_{n−1} + K_n,   K_n = H_n D_{n−1} + S^m K_{n−1}.

The last two identities together give the recursion of step 3.

**5. The first column.** It remains to average over the x_i. Applied to the vector (1, …, 1), S^d gives |x_1 ⋯ x_d|² with cyclic indices. Its mean is w(d) = ∏_{e<d} (⌊e/m⌋ + 1). Let Φ be the linear map with Φ(S^d) = w(d). For 1 ≤ j ≤ m, w(m(n−1) + j) = (n−1)!^m n^j, so each of the m terms of S^{m(n−1)+1} H_n contributes n^m (n−1)!^m = n!^m. Therefore

    Φ(K_n) = n!^m (1 + mn),
    Φ(D_n) = n!^m Σ_{j=0}^{n} (1 + mj) = n!^m (n + 1)(1 + mn/2).

The normalisation of the weight is N! ∏_{k<N} k!^m. Dividing by it, with n = N − 1, leaves exactly 1 + m(N − 1)/2. ∎

## What Lean checks

`GinibreOverlap.lean` compiles with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and only the standard axioms.

- `Gin.overlap` is the conjecture for all m ≥ 1 and N ≥ 1, **with the average written in the triangular form of step 1**, which is the measure in Eq. (23) of the paper. The overlap is |ℓ|²|r|² for any left and right eigenvectors of the triangular product, for the first eigenvalue, with ℓ·r = 1. No hypothesis is taken from the literature.
- `Gin.weight_integral` is the normalisation constant.

**Not in Lean:** step 1, the change of variables from Ginibre matrices to the triangular form. It is a known theorem (Akemann and Burda, 2012, reference [45] of the paper), and the paper starts from it as well.

## Checks by computer

`check.py` runs in about 20 seconds, with output in `check_output.txt`.

- Exact values in the triangular form for ten pairs (N, m), up to N = 4, computed directly from the definition and without using the proof. All agree with the formula.
- Simulation with genuine Ginibre matrices for six pairs, up to N = 8, which also tests step 1. All agree within 1.5%. The overlap has heavy tails, so such averages converge slowly.

## Earlier work

The case m = 1 is due to Chalker and Mehlig, and N = 2 and (N, m) = (3, 2) are in the paper. We searched arXiv, the web, GitHub and DataCite on 27 December 2026 and found no earlier proof of the general formula. We could not go through the full list of papers that cite the original one.

## Files

- `writeup.md`: this text
- `GinibreOverlap.lean`: the Lean proof
- `check.py`, `check_output.txt`: exact checks and simulation
