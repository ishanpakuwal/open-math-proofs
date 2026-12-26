# Smallest eigenvalues of isogeometric stiffness matrices: proof of the Garoni–Manni–Pelosi–Serra-Capizzano–Speleers conjecture

**AI-assisted proof (Claude)**

## Source

C. Garoni, C. Manni, F. Pelosi, S. Serra-Capizzano, H. Speleers, *On the spectrum of stiffness matrices arising from isogeometric analysis*, Numer. Math. 127 (2014) 751–799, **Conjecture 1**: for every p ≥ 1 and every fixed j ≥ 1,

    lim_{n→∞} n² λ_j(K_n^[p]) = j² π².

The same conjecture is restated for generalized B-splines by F. Roman (arXiv 1703.03953, 2017, eq. (9)), who notes that in the polynomial case "it has been verified numerically". The 2014 paper proves the analogous limit only for a Toeplitz approximation of K (its Lemma 12) and gets two-sided interlacing bounds (Remark 8), which do not settle it.

**Setting (as in the paper).** B-splines N_1, …, N_{n+p} of degree p on [0,1], open uniform knot vector with n elements of length 1/n. Dirichlet conditions remove N_1 and N_{n+p}. For x ∈ R^{n+p−2} put v = Σ_i x_i N_{i+1}. Then

    xᵀ K x = (1/n) ∫₀¹ v'²,      xᵀ M x = n ∫₀¹ v²,

where K = K\_n^[p] (paper's eq. (55): nK = [∫N'\_{j+1}N'\_{i+1}]) and M = M\_n^[p] (the paper's mass matrix, with (1/n)M = [∫N\_{j+1}N\_{i+1}]). Let μ\_j = μ\_j(n,p) be the Rayleigh–Ritz (Galerkin) eigenvalues of −u'' = μu, u(0)=u(1)=0, in this spline space. These are the eigenvalues of the pencil (n²K, M).

## Theorem

For every p ≥ 1 there is C_p (independent of n and j) such that for n ≥ 2p+2 and every j,

    μ_j (1 − C_p μ_j / n²)  ≤  n² λ_j(K)  ≤  μ_j.

The lower bound is informative only when C_p μ_j < n² (which is what Step 4 needs); otherwise it is weaker than the trivial λ_j(K) > 0. Since μ_j → j²π² (in fact μ_j = j²π² + O(n^{−2p})), for fixed j this holds for all large n and gives n² λ_j(K) = j²π² + O_{p,j}(n^{−2}). In particular Conjecture 1 holds.

## Proof

**Step 1 (M ≤ I).** M has nonnegative entries. Row i sums to at most n∫N_{i+1}, because the removed N_1 and N_{n+p} only lower the sum and the B-splines form a partition of unity. Also ∫N_i = (t_{i+p+1} − t_i)/(p+1) ≤ 1/n. By Gershgorin, λ_max(M) ≤ 1, so xᵀMx ≤ |x|².

**Step 2 (upper bound).** By the min–max principle, and since xᵀKx ≥ 0,

    λ_j(K) = min_{dim S = j} max_{x∈S} xᵀKx/|x|²  ≤  min_S max_S xᵀKx/xᵀMx = μ_j/n².

**Step 3 (key lemma).** There is C_p with xᵀ(I − M)x ≤ C_p xᵀKx for all x and all n ≥ 2p+2.

*Proof.* For each element e put w_{i,e} = n∫_e N_i ≥ 0. Then Σ_e w_{i,e} = n∫N_i, and on each e we have Σ_i w_{i,e} = n∫_e 1 = 1 (partition of unity). Write y_e for the local coefficient vector of e: the coefficients of the p+1 B-splines active on e, with the removed coefficient set to 0 on the two end elements. Then

    |x|² − n‖v‖² = Σ_i (1 − n∫N_{i+1}) x_i² + Σ_e q_e(y_e),     q_e(y) = Σ_i w_{i,e} y_i² − n‖v‖²_{L²(e)},

and xᵀKx = Σ_e r_e(y_e) with r_e(y) = (1/n)‖v'‖²_{L²(e)} ≥ 0.

Map e affinely to [0,1]. Then w_{i,e}, n‖v‖²_e and (1/n)‖v'‖²_e become functions of y alone. For n ≥ 2p+2 only finitely many reference configurations occur: the p elements at each end, and one interior type. So it suffices to prove q_e ≤ C r_e on each configuration.

- **Interior and near-boundary elements** (e ≠ e_1, e_n). The p+1 active B-splines are locally linearly independent and sum to 1 on e. Let 1 be the all-ones vector. Then q_e(c·1 + z) = q_e(z) for all c and z: the quadratic part gives q_e(c·1) = c² − c² = 0, and the cross term is c(Σ_i z_i w_{i,e} − n∫_e v_z) = 0. Also r_e(z) = 0 forces v_z to be constant on e, so z ∈ span(1). Hence r_e is positive definite on R^{p+1}/span(1), and q_e is a quadratic form on the same quotient. So q_e ≤ C_e r_e.
- **End elements** e_1 (and e_n, by symmetry). The removed spline N_1 is the only B-spline that is nonzero at x = 0, so v(0) = 0. If r_{e_1}(y) = 0, then v is constant on e_1, hence v ≡ 0 there and y = 0. So r_{e_1} is positive definite on the active coefficients, and |q_{e_1}(y)| ≤ C|y|² ≤ C' r_{e_1}(y).
- **Boundary correction.** 1 − n∫N_{i+1} ≠ 0 only for the p−1 functions next to each end, namely N_2, …, N_p on the left. All of them are active on e_1, so Σ_i (1 − n∫N_{i+1}) x_i² ≤ C r_{e_1}(y_{e_1}) by the same positive definiteness, and likewise at the right end.

Summing over elements gives |x|² − xᵀMx ≤ C_p Σ_e r_e = C_p xᵀKx. ∎

**Step 4 (lower bound).** Let S be spanned by eigenvectors of K for λ_1, …, λ_j. For x ∈ S, xᵀKx ≤ λ_j(K)|x|² ≤ (μ_j/n²)|x|² by Step 2. The lemma then gives

    xᵀMx ≥ |x|² − C_p xᵀKx ≥ (1 − C_p μ_j/n²) |x|².

Hence, by min–max for the pencil,

    μ_j/n² ≤ max_{x∈S} xᵀKx/xᵀMx ≤ λ_j(K) / (1 − C_p μ_j/n²).

**Step 5 (μ_j → j²π²).** The spline space lies in H¹₀, so μ_j ≥ j²π² by min–max. Rayleigh–Ritz with the H¹₀-projections of sin(πx), …, sin(jπx) onto the spline space gives μ_j ≤ j²π² + O(n^{−2p}). This uses the standard degree-p spline approximation estimate ‖u − Πu‖_{H¹} = O(n^{−p}) for smooth u. Combining Steps 2, 4 and 5 proves the theorem. ∎

## Checks

`verify.py` builds K and M for p = 1..5 and n up to 320, using Gauss quadrature that is exact for these polynomial integrands, in double precision. It prints:

- n²λ_j/π² for j = 1..4, which approach 1, 4, 9, 16 with error about j⁴/n²;
- the Galerkin values μ_j;
- the best constant C_n = max xᵀ(I−M)x / xᵀKx, which stays bounded: 1/6 for p=1, 0.65 for p=2, 1.77 for p=3, 4.55 for p=4, 11.6 for p=5;
- λ_max(M) ≤ 1;
- a check that both bounds of the theorem hold.

Output: `verify_output.txt`. These are floating-point illustrations. The proof does not depend on them.

A side observation: for larger p and small n, K has spurious small eigenvalues from the high-frequency end. Its symbol is (2−2cos θ)h_{p−1}(θ), which is tiny but positive at θ = π. For example, p = 8, n = 40 gives n²λ_1/π² ≈ 0.77. These eigenvalues are of order f_p(π), independent of n, so n² times them tends to infinity. They do not affect the fixed-j limit, but they explain why convergence looks slow for large p.

## Remarks

- **Generalized B-splines** (Roman's version, 1703.03953 eq. (9)). The proof uses only nonnegativity, local support, local linear independence, partition of unity, and scale-invariance of the reference element. For GB-splines, the reference configurations depend continuously on the scaled parameter α/n ∈ (0, α], and tend to the polynomial case as α/n → 0. A compactness argument should then give a uniform C_p. This write-up does not check the GB-spline definitions in detail, so that case is stated only as likely.
- The lemma is a "mass lumping" inequality: I − M is dominated by the stiffness matrix. This is what keeps low-frequency eigenvectors of K from feeling the non-identity mass matrix.

## Prior claims checked, and what was read

- **The 2014 paper itself:** read (KU Leuven repository copy, report version). Conjecture 1 is stated there in exactly the form above: "for every p ≥ 1 and for each fixed j ≥ 1, lim n²λ_j(K_n^[p]) = j²π²". The definitions of K and M (eqs. (54)–(55)), Theorem 8, Remark 3, Lemma 12 and Remark 8 were checked against it.
- **Roman, arXiv 1703.03953 (2017):** read in full; it restates the conjecture (eq. (9)) and gives no proof.
- **Garoni, Speleers, Ekström, Reali, Serra-Capizzano, Hughes, "Symbol-based analysis of finite element and isogeometric B-spline discretizations of eigenvalue problems: exposition and review", Arch. Comput. Methods Eng. 26 (2019):** read through a text extraction (whole text, in two parts). It does not state or prove this limit; its only conjecture is about positive definiteness of the symbol.
- **"Eigenvalue isogeometric approximations based on B-splines: tools and results" (Ekström et al.):** read through a text extraction. It cites the 2014 paper only for n² conditioning growth and does not mention the limit.
- **Lamsahel–Manni–Ratnani–Serra-Capizzano–Speleers, arXiv 2505.01487:** abstract only. It concerns outlier-free reduced spline spaces (Toeplitz±Hankel matrices), not this K.
- **Not read:** the GLT books by Garoni and Serra-Capizzano, the springer journal versions, and lecture notes on university sites that this session cannot reach. A proof in one of those cannot be ruled out.
- GitHub PR/issue search (arXiv id, keywords) and Zenodo search: nothing found.

## Lean check

`IgaStiffness.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound).

* **Checked:** Conjecture 1 in full (`IGA.conjecture1`): for every p ≥ 1 and every fixed j ≥ 1, n² λ_j(K_n^[p]) → j²π². The B-splines are defined by the Cox–de Boor recursion on the open uniform knots, K_n^[p] by its integrals, and λ_j as the j-th smallest eigenvalue with multiplicity.
* **Assumed:** nothing.
* **By hand only:** the sharper two-sided bound of the Theorem in terms of the Galerkin eigenvalues μ_j, and the O(n^{−2}) rate.

The Lean proof takes a shorter route than the text above. It does not use μ_j, Sobolev spaces or a spline approximation theorem.

1. *Stability.* On each element, every active coefficient of a spline of degree q is bounded by its mean square there, with a constant that depends only on q. This is an induction on q through the derivative formula, and it replaces the finitely many reference elements of Step 3.
2. *Lower bound.* Let y_e = v(e/n) be the grid values of the spline v with coefficients x. By Cauchy–Schwarz, Σ(y_{e+1} − y_e)² ≤ xᵀKx. By Step 1, |x|² ≤ (1+ε)|y|² + C_p(1+1/ε) xᵀKx. The path Laplacian has eigenvalues 2 − 2cos(jπ/n), so min–max gives (2 − 2cos(jπ/n))(1 − C_p(1+1/ε)λ_j) ≤ (1+ε)λ_j.
3. *Upper bound.* Take as coefficients the values of Σ a_m sin(mπx) at the Greville points. Then v' is within O(1/n) of the derivative of that sum, and |x|²/n is at least the integral of its square minus O(1/n).
