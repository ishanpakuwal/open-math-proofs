# The Goldberger–Neumann product conjecture for nonnegative matrices is true

**AI-assisted proof (Claude)**

## Question

A. Goldberger and M. Neumann, *An improvement of an inequality of Fiedler leading to a new conjecture on nonnegative matrices*, Czechoslovak Math. J. 54 (2004) 773–780, doi:10.1007/s10587-004-6425-5.

> **Conjecture 1.7.** Let $`A`$ be an $`n\times n`$ nonnegative matrix with spectral radius 1 and whose nonzero eigenvalues are $`\lambda_1=1,\lambda_2,\dots,\lambda_k`$. Then
> ```math
> \prod_{i=2}^k(1-\lambda_i)\ \le\ \sum_{i=2}^k(1-\lambda_i). \tag{1.8}
> ```

The same inequality is (1.12) of their Conjecture 1.10, for spectral radius $`\rho`$: $`\prod_{i\ge2}(\rho-\lambda_i)\le\rho^{k-2}\sum_{i\ge2}(\rho-\lambda_i)`$. The authors proved it when the whole spectrum is real (Theorem 1.8). Eigenvalues are counted with multiplicity. Conjecture 1.10 also contains a polynomial inequality (1.11), which implies (1.12). We do **not** prove (1.11).

The conjecture sharpens the consequence $`\prod_{i\ge2}(\rho-\lambda_i)\le k\rho^{k-1}`$ of the Boyle–Handelman inequality: since $`\sum_{i\ge2}(\rho-\lambda_i)=k\rho-\operatorname{tr}A`$, it subtracts the trace.

## Result

**Theorem.** Let $`x_2,\dots,x_k`$ ($`k\ge3`$) be complex numbers, as a list closed under complex conjugation, with $`|x_i|\le1`$, and suppose $`s_m:=1+\sum_i x_i^m\ge0`$ for $`1\le m\le k-2`$. Put $`P=\prod_i(1-x_i)`$ and $`\delta=s_1`$. Then

```math
P\ \le\ k\,e^{-(1-2/k)\,\delta},
```

and

```math
P\ \le\ \sum_i(1-x_i)=k-\delta .
```

For a nonnegative matrix with spectral radius 1, the nonzero eigenvalues other than one copy of $`\rho=1`$ form such a list: $`|\lambda|\le\rho`$, the spectrum is closed under conjugation, and $`s_m=\operatorname{tr}A^m\ge0`$. So Conjecture 1.7 holds, and by scaling so does (1.12). The case $`k=2`$ is an equality.

Equality in both bounds holds for the cyclic permutation matrix of order $`k`$ ($`\delta=0`$, $`P=k`$). The first bound uses only $`s_1,\dots,s_{k-2}`$. Lists with only $`s_1,s_2\ge0`$ can violate (1.8) once $`k\ge5`$ (numerically, ratio up to about 1.106).

## Proof

Write $`N=k`$, $`n=N-1`$, $`\theta_j=2\pi j/N`$ and $`f(\theta)=\log|1-e^{i\theta}|=\tfrac12\log(2-2\cos\theta)`$.

**Step 1 (a cosine majorant).** Let $`T(\theta)=a-\sum_{m=1}^{N-2}w_m\cos m\theta`$ be the cosine polynomial that agrees with $`f`$ and $`f'`$ at $`\theta_1,\dots,\theta_{N-1}`$.
- *Existence and uniqueness.* In the variable $`c=\cos\theta`$ this is Hermite interpolation by a polynomial of degree $`\le N-2`$. The conditions are double nodes $`c_j=\cos\theta_j`$ for $`0<\theta_j<\pi`$, plus, for even $`N`$, a simple node $`c=-1`$ (where the $`\theta`$-derivative of any cosine polynomial vanishes, and $`f'(\pi)=0`$). That makes exactly $`N-1`$ conditions for $`N-1`$ coefficients.
- *Sign.* The Hermite remainder is $`f-T=f^{(N-1)}(\xi)/(N-1)!\cdot\prod(c-c_j)^2\,[(c+1)]`$. Every $`c`$-derivative of $`\tfrac12\log(2-2c)`$ is negative on $`[-1,1)`$, so $`f\le T`$ on the circle minus the point 1.
- *Extension to the disc.* The function $`g(x)=(1-x)\exp\big(\sum_m w_mx^m-a\big)`$ is holomorphic and has $`|g|\le1`$ on the unit circle. By the maximum modulus principle $`|g|\le1`$ on the closed disc, that is, $`\log|1-x|\le\operatorname{Re}\big(a-\sum_m w_mx^m\big)`$ for $`|x|\le1`$.

**Step 2 (the weights are nonnegative, and $`w_1=1-2/N`$).** Allow a term $`w_{N-1}`$ (it turns out to be 0) and put $`S_m=w_m+w_{N-m}`$.
- *Derivative conditions.* $`\sum_m m w_m\sin m\theta_j=f'(\theta_j)=\tfrac12\cot(\theta_j/2)=\sum_{m=1}^{N-1}(\tfrac12-\tfrac mN)\sin m\theta_j`$. The second identity follows from $`\sum_{m<N}mz^m=N/(z-1)`$ for $`z^N=1\ne z`$. Since the vectors $`(\sin m\theta_j)_j`$ for $`m<N/2`$ are independent and $`\sin(N-m)\theta_j=-\sin m\theta_j`$, this gives $`m w_m-(N-m)w_{N-m}=1-2m/N`$, hence $`Nw_m=(N-m)S_m+1-2m/N`$.
- *$`w_1`$.* Taking $`w_{N-1}=0`$ gives $`S_1=1-2/N`$, and then $`w_1=1-2/N`$.
- *Value conditions.* Grouping the convergent series $`f(\theta)=-\sum_{m\ge1}\cos(m\theta)/m`$ in blocks of $`N`$ terms and using $`\sum_{m=1}^{N-1}\cos m\theta_j=-1`$ gives $`S_m=C+g(m)`$ with $`g(m)=\sum_{r\ge0}\big[\tfrac1{rN+m}+\tfrac1{rN+N-m}-\tfrac2{(r+1)N}\big]`$.
- *Positivity.* $`g(m)-1/m`$ is increasing for $`0<m<N`$, since each $`\tfrac1{rN+m}+\tfrac1{rN-m}`$, $`r\ge1`$, is. Hence $`S_m\ge 1/m-2/N`$ and $`Nw_{N-m}=mS_m-(1-2m/N)\ge0`$. So every $`w_m\ge0`$.

**Step 3 (the constant).** At the nontrivial $`N`$-th roots of unity $`T=f`$, $`\prod_j|1-\omega^j|=N`$, and $`\sum_j\omega^{jm}=-1`$ for $`1\le m\le N-2`$. So $`na+\sum_m w_m=\log N`$. For the list $`x_i`$, with $`q_m=-\sum_i x_i^m=1-s_m\le1`$:

```math
\log P\le na+\sum_m w_mq_m\le na+\sum_m w_m-w_1(1-q_1)=\log N-(1-2/N)\delta .
```

(If some $`x_i=1`$, then $`P=0`$.)

**Step 4 (the conjecture).**
- $`N=3`$: $`P=1-x_2-x_3+x_2x_3\le 2-x_2-x_3`$, because $`x_2x_3\le1`$.
- $`N\ge4`$ and $`\delta\le N-1`$: the function $`\varphi(\delta)=Ne^{-(1-2/N)\delta}-(N-\delta)`$ is convex with $`\varphi(0)=0`$, and $`\varphi(N-1)\le0`$ because $`\log N\le(N-1)(N-2)/N`$. So $`P\le N-\delta`$.
- $`\delta>N-1`$, that is $`y:=\sum(1-x_i)<1`$: since $`|1-x|^2\le2(1-\operatorname{Re}x)`$, AM–GM gives $`P\le(2y/n)^{n/2}\le 2y/n\le y`$. ∎

## Numerical checks

Numerical checks: for $`N=3,\dots,12`$ the interpolant satisfies $`w_1=1-2/N`$, all $`w_m>0`$, $`T\ge f`$ and $`na+\sum w=\log N`$ to $`10^{-15}`$. No violation of (1.8) was found in random and optimised nonnegative matrices up to order 6, in circulants up to order 9, or in lists with $`s_1,\dots,s_{39}\ge0`$.

## Lean

Complete: `lean/GoldbergerNeumann.lean` (1,550 lines, about 10 s, Lean 4.36 with Mathlib; axioms propext, Classical.choice, Quot.sound only; no `sorry`, no `native_decide`). Nothing in the main claim is cited.
- `GN.goldberger_neumann_conjecture`: Conjecture 1.7 as stated. $`A`$ is a nonnegative real $`k\times k`$ matrix, the nonzero roots of its complex characteristic polynomial (with multiplicity) are $`1,x_1,\dots,x_n`$ with $`n\ge1`$ and $`|x_i|\le1`$; then $`\prod|1-x_i|\le\sum(1-\operatorname{Re}x_i)`$.
- `GN.goldberger_neumann_matrix_rho`: the same for spectral radius $`\rho>0`$, i.e. (1.12): $`\prod|\rho-x_i|\le\rho^{n-1}\sum(\rho-\operatorname{Re}x_i)`$ (the paper's $`k`$ is $`n+1`$). The case $`n=1`$ (paper's $`k=2`$) is included.
- `GN.goldberger_neumann_real`: both sides are real numbers, and $`\prod(\rho-x_i)\le\rho^{n-1}\sum(\rho-x_i)`$ literally.
- `GN.goldberger_neumann_list` and `GN.goldberger_neumann_strong`: the list form and the exponential bound, for $`n\ge2`$ complex numbers with $`|x_i|\le1`$ and $`\operatorname{Re}(1+s_m)\ge0`$ for $`m=1,\dots,n-1`$ (no conjugation closure needed).
- `GN.trace_pow_eq_sum_roots`: $`\operatorname{tr}A^m=\sum\lambda^m`$ over the roots of the characteristic polynomial (proved via $`X^m-s=\prod_i(X-\zeta^it)`$ and multiplicativity of the determinant).
- Also in Lean: the explicit Hermite weights (discrete Fourier transform at the roots of unity), their positivity (Abel limit $`r\to1^-`$ of $`\log|1-r\omega^j|=-\sum r^k\cos(k\theta_j)/k`$ and convexity of $`r^k/k`$), the Hermite sign argument (iterated Rolle), the circle-to-disc step (maximum modulus), and the final convexity/AM–GM step.

## Earlier claims

No statement of Conjecture 1.7 being settled was found, but see the 2009 paper below, which may already contain it.
- Searched: GitHub issues, code and READMEs; Z. He's index; MathNotSlop; 12fn; the open-math-swarm, LuminaBench, Toolblox, kolinhuang, Kazeshima and 1337isnot1337 lists; DataCite (no records on Goldberger–Neumann; "Boyle–Handelman" returns only realizability work); OpenAlex citers of the 2004 paper (3) and of Goldberger–Neumann, Proc. AMS 137 (2009) 1529–1538 (2).
- D. Goel, Zenodo 24970196 (2026) concerns the Boyle–Handelman *spectral* (realizability) conjecture, a different statement.
- **Possible earlier result, not checked.** Goldberger–Neumann, Proc. AMS 137 (2009) 1529–1538 (MR 2470809). Its abstract states the Boyle–Handelman inequality (∗) $`\prod_{i=0}^r(x-\lambda_i)\le x^{r+1}-\lambda_0^{r+1}`$ for $`x\ge\lambda_0`$, and then says: "Here we prove a slightly stronger inequality than in (∗) from which it follows that the Boyle–Handelman conjecture is true." They prove it for lists that satisfy the trace conditions for every $`k\ge1`$: "we do not start from the assumption that the $`\lambda_i`$’s are eigenvalues of a nonnegative matrix." We have not seen that stronger inequality: the full text was not available to us. If it carries a trace term, then at $`x=\lambda_0`$ it may already imply Conjecture 1.7, and so our main result. **We therefore do not claim to be first.** What is new here, as far as we can tell, is the proof (which needs only $`s_1,\dots,s_{k-2}\ge0`$) and the complete Lean formalisation.
