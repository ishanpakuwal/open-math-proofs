# ℓ1-regularised LQR can have three global minima

**AI-assisted proof (Claude)**

**Source.** B. Gravell, Y. Guo and T. Summers, "Sparse optimal control of networks with multiplicative noise via policy gradient", IFAC-PapersOnLine 52(20) (2019), arXiv 1905.13548, Section 3.3. They minimise the LQR cost with multiplicative noise plus a sparsity-promoting regulariser, J(K) + λ‖K‖, over stabilising gains, using policy gradient and proximal gradient. They write: "We conjecture that for the regularized LQRm problem there are at most two local minima, one associated with the LQRm cost and one associated with the regularization which tends to be more sparse."

**Answer: no.** Here is a noise-free instance (the special case of LQRm with all noise variances zero; the paper's own example in the same section also has no multiplicative noise). With the entrywise ℓ1 regulariser, it has at least three distinct global minimisers, and hence at least three local minima.

## Theorem

Let n = m = 3, x_{t+1} = A x_t + B u_t, u_t = K x_t, with

A = [[3/5, 2/5, 2/5], [2/5, 3/5, 2/5], [2/5, 2/5, 3/5]],  B = Q = I,  R = (1/10) I,  x_0 ~ N(0, I),  λ = 10,

J(K) = E Σ_t (x_tᵀ Q x_t + u_tᵀ R u_t) = tr P_K, where P_K = Q + KᵀRK + (A+BK)ᵀ P_K (A+BK), for Schur-stable A + BK.

Then F(K) = J(K) + λ Σ_ij |K_ij| has at least three distinct global minimisers on the set of stabilising gains. They are K*, CK*Cᵀ and C²K*C²ᵀ, where C is the cyclic permutation matrix. Each of them is therefore a local minimum point, so there are more than two.

The proof does not show that these points are isolated local minima. Numerically they are: at K̂, the Hessian of J restricted to the support is positive definite (smallest eigenvalue about 3.6), and the gradients off the support lie strictly inside (−λ, λ).

## Proof

1. **A minimiser exists.** F is continuous on the open set of stabilising gains. It tends to +∞ at the boundary of that set, because J(K) ≥ Σ_t ‖(A+BK)^t‖_F², and it also tends to +∞ as ‖K‖ → ∞, because of the ℓ1 term. So its sublevel sets are compact.

2. **Symmetry.** CACᵀ = A, and B, Q, R and the covariance of x_0 are multiples of I. Hence J(CKCᵀ) = J(K) and ‖CKCᵀ‖₁ = ‖K‖₁, so F is invariant under K ↦ CKCᵀ. This map generates a group of order 3. So if a global minimiser K* is not fixed by it, its orbit consists of three distinct global minimisers.

3. **Gains fixed by the symmetry are costly.** A gain with CKCᵀ = K is circulant, K = circ(c₀, c₁, c₂). It commutes with A, and the unitary Fourier matrix diagonalises both. The eigenvalues of A are a = (7/5, 1/5, 1/5), and those of K are κ_j = c₀ + c₁ω^j + c₂ω^{2j}, where ω = e^{2πi/3}. So
   J(K) = Σ_j (1 + r|κ_j|²) / (1 − |a_j + κ_j|²),  with r = 1/10,
   and stability means |a_j + κ_j| < 1 for every j. Put s = |c₀| + |c₁| + |c₂|. Then ‖K‖₁ = 3s and |κ_j| ≤ s, and |a_j + κ_j| ≥ ||a_j| − |κ_j||. Hence
   F(K) ≥ min over s ≥ 0 of [ Σ_j min_{0 ≤ t ≤ s} (1 + r t²)/(1 − (|a_j| − t)²) + 3λ s ].
   An exact rational evaluation on a grid of step 1/500 (code/verify.py) gives a rigorous lower bound: this is **≥ 22.075**. The bound uses monotone cell bounds, and s ≥ 3 already gives F ≥ 90.

4. **A non-circulant gain does better.** Take
   K̂ = [[−0.0762, 0, 0], [−0.3361, −0.0722, 0], [−0.4356, −0.3309, −0.0746]].
   In exact rational arithmetic, the Lyapunov equation has a solution P ≻ 0, and the right-hand side I + r K̂ᵀK̂ ≻ 0 too. This certifies that A + K̂ is Schur stable and that J(K̂) = tr P. The result is F(K̂) = 20.79471794… < 22.075.

So no global minimiser is circulant, and by step 2 there are at least three global minimisers. ∎

**A simpler bound for step 3 (used in the Lean).** Complex numbers are not needed. A circulant gain K has every row summing to the same number κ. Then every row of (A + K)^t sums to (7/5 + κ)^t, and every row of K(A + K)^t sums to κ(7/5 + κ)^t. Also Σ_ij X_ij² ≥ (row sum)² for a 3 × 3 matrix whose rows all have the same sum. So the stage cost at time t is at least (7/5 + κ)^{2t}(1 + κ²/10), and at t = 0 it is at least 3 + κ²/10. The ℓ1 term is at least 30|κ|. Summing gives F ≥ (1 + κ²/10)/(1 − (7/5 + κ)²) + 2 + 30|κ| ≥ 21 when (7/5 + κ)² < 1, and F = ∞ otherwise. This holds for every gain with equal row sums.

## Lean

lean/RegularizedLQR.lean (Lean 4.36 with Mathlib; 82 theorems; standard axioms only (propext, Classical.choice, Quot.sound); no sorry) proves the theorem in full.
- `RLQR.main`: there are three pairwise distinct gains K₁, K₂, K₃. Each is a global minimiser of F over all real 3 × 3 matrices, has F < ∞, and is stabilising ((A + K)^t → 0).
- The cost is defined as the ENNReal sum Σ_t [‖(A+K)^t‖_F² + (1/10)‖K(A+K)^t‖_F²], which is E Σ_t (‖x_t‖² + ‖u_t‖²/10) for x₀ ~ N(0, I). It is infinite for gains that are not stabilising.
- `F_ge_of_rowSum`: any gain with equal row sums has F ≥ 21. `rowSum_of_rot`: gains fixed by the cyclic symmetry have equal row sums.
- `F_Khat`: F(K̂) ≤ 20.942. The proof telescopes with a rational matrix P̃ (trace 7.686) such that P̃ and P̃ − (A+K̂)ᵀP̃(A+K̂) − (I + K̂ᵀK̂/10) are positive definite; each comes with an explicit LDLᵀ sum of squares, checked by `ring`.
- `exists_global_min`: F is lower semicontinuous (an ENNReal sum of continuous terms plus a continuous term), and it is minimised over the compact box [−3, 3]⁹. Outside the box F ≥ 30.
- Not in Lean: that the minima are isolated (numerical only, see above).

## Remarks

- Numerically (proximal gradient from many starts; code/pg.py and code/circ.py), the three minimisers are the cyclic images of K* ≈ K̂, with F = 20.794717894…. At K*, the gradient equals +λ on the support and lies strictly inside (−λ, λ) off the support (values 7.69, 5.01 and 7.73). The same symmetric family gives 3 to 5 distinct local minima for other values of (α, β, r, λ) in A = circ(α, β, β). Random 2- and 3-state instances showed only one minimum.
- The mechanism is symmetry breaking. A permutation-symmetric plant whose sparsest good controller uses the actuators unevenly has a whole orbit of minimisers. With n actuators in a cycle, the same idea should give n minimisers. This is not proved here.
- The regulariser families in the paper (row and column norms, group lasso) are also invariant under simultaneous permutations, so step 2 applies to them. Only the bound in step 3 is specific to ℓ1.

## Earlier claims

We found no earlier proof.

- OpenAlex lists 6 works citing the IFAC version; none revisits the conjecture. Park et al. 2007.06202 (structured policy iteration for ℓ1-regularised LQR) does not mention it.
- Later work by the same authors: the journal paper *Learning optimal controllers for linear systems with multiplicative noise via policy gradient* (IEEE TAC; arXiv 1905.13547) has no regulariser and mentions sparsity only as future work.
- GitHub code, issue and README searches find only the authors' code repository (TSummersLab/polgrad-multinoise). A web search of the conjecture's wording finds only the paper.
- The IFAC-PapersOnLine text itself (doi 10.1016/j.ifacol.2019.12.176) could not be read from here; the quote is from arXiv v1, the only version.
