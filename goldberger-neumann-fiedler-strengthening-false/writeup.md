# Goldberger–Neumann's strengthening of Fiedler's inequality is false

**AI-assisted proof (Claude)**

## Question

A. Goldberger and M. Neumann, *An improvement of an inequality of Fiedler leading to a new conjecture on nonnegative matrices*, Czechoslovak Math. J. 54 (2004) 773–780.

Write $`\det(\lambda I-A)=\lambda^n+\sum_{i=1}^n a_i(A)\lambda^{n-i}`$. The paper states:
- **Theorem 1.5**, inequality (1.6): for every nonnegative $`n\times n`$ matrix $`A`$ with spectral radius 1 and every $`\lambda\ge1`$, $`\det(\lambda I-A)+\sum_{i=1}^{n-1}|a_i(A)|(\lambda-1)^i\le\lambda^n-1`$. This comes from Lemma 1.4, the same bound with $`\varepsilon_i a_i`$ for any signs $`\varepsilon_i=\pm1`$. Theorem 1.9 is the version for spectral radius $`\rho`$.
- **Conjecture 1.10**, inequality (1.11): if the nonzero eigenvalues are $`\lambda_1=\rho,\lambda_2,\dots,\lambda_k`$, then $`\prod_{i=1}^k(\lambda-\lambda_i)+\sum_{i=1}^{k-1}\rho^{k-2i}|a_i(A)|(\lambda-\rho)^i\le\lambda^k-\rho^k`$ for all $`\lambda\ge\rho`$.

The other half of Conjecture 1.10, inequality (1.12) (= Conjecture 1.7), is true: see our result "The Goldberger–Neumann product conjecture for nonnegative matrices is true" ([repo number 289](../nonnegative-matrix-perron-product-bound/writeup.md)).

## Result

**Theorem.** Inequality (1.11) is false, and so are Lemma 1.4 (with $`\varepsilon_2=-1`$), Theorem 1.5 and the first inequality of Theorem 1.9, already for $`3\times3`$ row-stochastic matrices.

- $`A=\begin{pmatrix}0&1&0\\0&0&1\\1/4&3/4&0\end{pmatrix}`$ has $`\det(\lambda I-A)=\lambda^3-\tfrac34\lambda-\tfrac14=(\lambda-1)(\lambda+\tfrac12)^2`$. Its eigenvalues $`1,-\tfrac12,-\tfrac12`$ are all nonzero, so $`k=n=3`$ and $`\rho=1`$. Here $`a_1=0`$ and $`a_2=-\tfrac34`$, and

```math
\prod_{i=1}^3(\lambda-\lambda_i)+|a_1|(\lambda-1)+|a_2|(\lambda-1)^2=\lambda^3-1+\tfrac34(\lambda-1)(\lambda-2).
```

The left side exceeds $`\lambda^3-1`$ for every $`\lambda>2`$. For example, at $`\lambda=3`$ it is $`55/2>26`$. This refutes (1.11), and, since $`k=n`$, also (1.6) and Theorem 1.9.
- The 0–1 matrix $`P=\begin{pmatrix}0&1&0\\0&0&1\\0&1&0\end{pmatrix}`$ (eigenvalues $`1,-1,0`$, so $`a_1=0`$, $`a_2=-1`$) gives $`\det(\lambda I-P)+|a_2|(\lambda-1)^2=\lambda^3-1+(\lambda-1)(\lambda-2)`$, which also violates (1.6) for every $`\lambda>2`$. It does not refute (1.11), because there $`k=2`$.

**Where the proof of Lemma 1.4 breaks.** The rank-deficient step writes $`P=AB`$, $`Q=BA`$ of size $`r<n`$, and applies the induction hypothesis to $`Q`$. That hypothesis covers only $`\sum_{i=1}^{r-1}\varepsilon_i a_i(Q)(\lambda-1)^i`$. The sum for $`P`$ runs to $`n-1\ge r`$, so it also contains the term $`\varepsilon_r a_r(Q)(\lambda-1)^r=\varepsilon_r a_r(P)(\lambda-1)^r`$, which the hypothesis does not control. For the matrix $`P`$ above, $`r=2`$, and that term is $`(\lambda-1)^2`$ when $`\varepsilon_2=-1`$.

Fiedler's inequality $`\det(\lambda I-A)\le\lambda^n-\rho^n`$ and the Boyle–Handelman product inequality (1.2) are not affected. The paper derives Corollary 1.6, inequality (1.7), and the second inequality of Theorem 1.9 from Lemma 1.4. Both statements are nevertheless true: they are the case of our repo number 289 with the zero eigenvalues kept in the list, and that is proved in Lean there. Theorem 1.8 (real spectra) does not use Lemma 1.4.

## Lean

`lean/GoldbergerNeumannCounterexample.lean` (Mathlib; axioms propext, Classical.choice, Quot.sound only; no `sorry`).
- `GN11.A_nonneg`: the entries of $`A`$ are nonnegative.
- `GN11.A_charpoly`, `GN11.A_charpoly_factor`: the characteristic polynomial and its factorisation.
- `GN11.A_roots`: the complex roots are $`\{1,-\tfrac12,-\tfrac12\}`$.
- `GN11.ineq_1_11_false`: the identity above and the strict violation for every $`\lambda>2`$.
- `GN11.theorem_1_5_false`: the violation of (1.6) by $`P`$.

## Earlier claims

**This was refuted earlier.** The GitHub repository KAVentures/conjectures, folder [conjectures/goldberger-neumann-determinant](https://github.com/KAVentures/conjectures/tree/main/conjectures/goldberger-neumann-determinant) (commit 63d8f07, dated 28 November 2026), gives the family $`A_t=\begin{pmatrix}0&1&0\\0&0&1\\1-t&t&0\end{pmatrix}`$, $`0<t<1`$, which violates (1.11) for every $`x>2`$, refutes Lemma 1.4 (with $`\varepsilon_2=-1`$), Theorem 1.5 and the first assertion of Theorem 1.9, and identifies the same gap in the proof of Lemma 1.4. Our matrix is their $`A_{3/4}`$, and our 0–1 matrix is their $`A_1`$. It is the first refutation we know of; ours is a later, independent example, and what it adds is the complete Lean proof.

Also searched: GitHub issues, MathNotSlop, Z. He's index, the OpenAlex citers of the 2004 paper (Kirkland–Neumann 2004, an In Memoriam, Goldberger–Neumann PAMS 2009). The PAMS 2009 abstract concerns only the Boyle–Handelman inequality under trace conditions; its full text was not read.
