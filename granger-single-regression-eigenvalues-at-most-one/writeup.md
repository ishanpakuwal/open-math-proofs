# The eigenvalues in the null distribution of single-regression Granger causality are at most 1

**AI-assisted proof (Claude)**

**Question.** A. J. Gutknecht and L. Barnett, "Sampling distribution for single-regression Granger causality estimators", Biometrika 110 (2023), [arXiv:1911.09625](https://arxiv.org/abs/1911.09625). Their Theorem 1 says that under the null hypothesis A\_{k,xy} = 0 for all k (y does not Granger-cause x), N·F̂ tends to χ²(I\_xx ⊗ Γ\_{yy|x}, I\_xx ⊗ [Γ⁻¹]\_yy). Here:
- Γ is the (pn × pn) autocovariance matrix of the stacked lags of the VAR(p) process;
- Γ\_{yy|x} solves Γ\_{yy|x} − A\_yy Γ\_{yy|x} A\_yyᵀ = Σ\_{yy|x}, with Σ\_{yy|x} = Σ\_yy − Σ\_yx Σ\_xx⁻¹ Σ\_xy. So Γ\_{yy|x} is the stacked autocovariance of a VAR(p) with coefficients A\_yy and innovation covariance Σ\_{yy|x}.

Conjecture 1 (arXiv, latest version, Section 3): "The eigenvalues of [Γ⁻¹]\_yy Γ\_{yy|x} satisfy λ\_i ≤ 1." The authors introduce it as a conjecture "which we have tested extensively empirically, but have so far been unable to prove rigorously".

**Result.** True. Two consequences that the paper states only under the conjecture, or not at all, now hold unconditionally (see "Consequences" below).

**Proof.**
1. Let ε = (ε\_x, ε\_y) be the innovations, with covariance Σ. Put η\_t = ε\_{y,t} − Σ\_yx Σ\_xx⁻¹ ε\_{x,t}. Then η is white noise with covariance Σ\_{yy|x}, and it is uncorrelated with ε\_{x,s} for every s and t: at s = t by construction, otherwise by whiteness.
2. Under the null the companion matrix is block triangular. Its spectrum is the union of the spectra of the x-block and the y-block, so the A\_yy recursion is stable.
3. Let V be the stationary solution of V\_t = Σ\_k A\_{k,yy} V\_{t−k} + η\_t, and put U = y − V. Then U\_t = Σ\_k A\_{k,yy} U\_{t−k} + Σ\_k A\_{k,yx} x\_{t−k} + Σ\_yx Σ\_xx⁻¹ ε\_{x,t}.
4. Under the null, x is an autonomous VAR driven by ε\_x alone. So U\_t and x\_t are linear in {ε\_{x,s} : s ≤ t}, and V is uncorrelated with (U, x) at all lags.
5. For the stacked lag vectors 𝐘 = 𝐔 + 𝐕 and 𝐗, the partial covariance is
   ([Γ⁻¹]\_yy)⁻¹ = Cov(𝐘) − Cov(𝐘,𝐗) Cov(𝐗)⁻¹ Cov(𝐗,𝐘) = Cov(𝐕) + [Cov(𝐔) − Cov(𝐔,𝐗) Cov(𝐗)⁻¹ Cov(𝐗,𝐔)] ⪰ Cov(𝐕) = Γ\_{yy|x}.
6. Hence [Γ⁻¹]\_yy^{1/2} Γ\_{yy|x} [Γ⁻¹]\_yy^{1/2} ⪯ I, and the eigenvalues of [Γ⁻¹]\_yy Γ\_{yy|x}, which are the same, are at most 1.

Only second moments are used; Gaussianity is not needed.

**Second proof (purely algebraic; this is the version checked in Lean).** Order the stacked state as (x-lags, y-lags), so Γ = [[Γ\_xx, Γ\_xy], [Γ\_yx, Γ\_yy]] and the companion matrix is A = [[A\_xx, 0], [A\_yx, A\_yy]] under the null. Then Γ = AΓAᵀ + Σ̃, where Σ̃ carries the innovation covariance Σ on the first lag of each block and is zero elsewhere. Write S = Γ\_yy − Γ\_yx Γ\_xx⁻¹ Γ\_xy, the Schur complement, so [Γ⁻¹]\_yy = S⁻¹. Write G = Γ\_{yy|x}, so G = A\_yy G A\_yyᵀ + R with R = Σ\_{yy|x} placed on the first y-lag.
1. For any matrices L and B, put q(L, B) = [L, B] Γ [L, B]ᵀ. Completing the square in L gives q(L, B) − B S Bᵀ = (L + B K) Γ\_xx (L + B K)ᵀ ⪰ 0, with K = Γ\_yx Γ\_xx⁻¹. Equality holds at L = −K, B = I, so S = q(−K, I).
2. Because A\_xy = 0, the Lyapunov equation gives q(L, B) = q(L A\_xx + B A\_yx, B A\_yy) + [L, B] Σ̃ [L, B]ᵀ. This is a ring identity.
3. The innovation part satisfies [L, I] Σ̃ [L, I]ᵀ ⪰ R for every L. This is step 1 again, applied to Σ in place of Γ, on the first-lag block only. Σ̃ itself is singular when p > 1, so the bound is proved on the first block, where Σ\_xx is invertible.
4. Take L = −K and B = I. By steps 2, 1 and 3, S = q(−K A\_xx + A\_yx, A\_yy) + [−K, I] Σ̃ [−K, I]ᵀ ⪰ A\_yy S A\_yyᵀ + R. Subtracting G = A\_yy G A\_yyᵀ + R gives S − G ⪰ A\_yy (S − G) A\_yyᵀ.
5. Iterating gives S − G ⪰ A\_yyⁿ (S − G) (A\_yyⁿ)ᵀ for every n. The right side tends to 0 because A\_yyⁿ → 0, which holds since the null VAR is stable and its companion matrix is block triangular. So S ⪰ G.
6. The eigenvalues of S⁻¹G are real and positive, because S⁻¹G is similar to the symmetric matrix S^{−1/2} G S^{−1/2}. So the Lean statement's "every real eigenvalue" covers all of them. G is positive definite, as the paper notes. So S is invertible, and S⁻¹G v = μ v with v ≠ 0 gives vᵀGv = μ vᵀSv with 0 < vᵀGv ≤ vᵀSv. Hence μ ≤ 1.

**Consequences.**
- *Γ-approximation scale.* The paper approximates the limit law by Γ(α, β) with β = σ²/μ = 2 Σλ\_i² / Σλ\_i (its eqs. for the mean and variance of a generalised χ²). Since 0 < λ\_i ≤ 1, we get Σλ\_i² ≤ Σλ\_i, so 0 < β ≤ 2. The paper states "0 ≤ β ≤ 2" only "if Conjecture 1 holds". Its two inequalities E[N F̂\_SR] ≤ E[N F̂\_LR] and Var[N F̂\_SR] ≤ Var[N F̂\_LR], also stated "assuming Conjecture 1", hold too: the means are Σλ\_i·n\_x ≤ p n\_x n\_y and the variances are 2 n\_x Σλ\_i² ≤ 2 p n\_x n\_y.
- *Ordinary χ² critical values are conservative.* The limit is Q = Σ λ\_i W\_i with W\_i iid χ²(n\_x), i = 1, …, p n\_y. With the same W\_i, Q ≤ Σ W\_i ∼ χ²(p n\_x n\_y) pointwise. So Q is stochastically dominated by χ²(p n\_x n\_y), the LR statistic's null law. If c\_α is the upper-α point of χ²(p n\_x n\_y), then P(N F̂\_SR > c\_α) → P(Q > c\_α) ≤ α, using that Q has a continuous distribution. So testing the single-regression estimator against ordinary χ² critical values is asymptotically conservative (valid, possibly less powerful than the paper's projection test). The strict inequality P(Q > c\_α) < α holds unless every λ\_i = 1. In the arXiv text we found no statement of this: the word "conservative" does not occur, and the paper compares the two laws only through its figure of Γ-approximation CDFs against the χ²(p n\_x n\_y) CDF.

**Check.** `scripts/check.py` takes 3,000 random null VAR models (n\_x, n\_y, p ≤ 3, near-unit-root cases excluded). The largest eigenvalue found is 0.99999999998. The value 1 is reached, for example, when the bracket in step 5 is singular.

**Lean.** COMPLETE for the algebraic proof, standard axioms only (propext, Classical.choice, Quot.sound). File `lean/SingleRegressionEigen.lean`, Lean 4.36 with Mathlib. Main theorem `GCE.conjecture`: for Γ = fromBlocks Γ\_xx Γ\_xy Γ\_xyᵀ Γ\_yy solving Γ = AΓAᵀ + Σ̃ with A\_xy = 0 and Σ̃ the first-lag embedding of a covariance Σ with Σ\_xx invertible, for G solving G = A\_yy G A\_yyᵀ + (embedded Σ\_{yy|x}) and positive definite, and with A\_yyⁿ → 0, every real eigenvalue μ of ([Γ⁻¹]\_yy) G is at most 1. Supporting results: `GCE.loewner` (S ⪰ G), `GCE.innovation_bound` (step 3), `GCE.inv_block_yy` ([Γ⁻¹]\_yy = S⁻¹), `GCE.eig_le_one`. Taken as hypotheses: the Lyapunov equations and A\_yyⁿ → 0, which is the stability of the null VAR. The probabilistic proof and the consequences are by hand. Small.

**Earlier claims.** None found. Searched:
- the 9 OpenAlex citers (titles; none on this question);
- GitHub issue and code search (only Barnett's MVGC2 toolbox and digest repos);
- He's index; DataCite;
- our own results.

We could NOT read the Biometrika text. All quotations above are from the arXiv TeX. The journal version may state, restate or settle the conjecture differently.
