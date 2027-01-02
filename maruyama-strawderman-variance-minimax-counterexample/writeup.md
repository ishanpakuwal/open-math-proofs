# Maruyama–Strawderman's minimax conjecture for generalized Bayes variance estimators is false

**AI-assisted proof (Claude)**

## Question

Y. Maruyama and W. E. Strawderman, *Improved robust Bayes estimators of the error variance in linear models*, J. Statist. Plann. Inference 143 (2013) 1091–1097 (arXiv:1004.0234v3), Remark 3.2.

**Model.** The model is $`y = \alpha 1_n + X\beta + \sigma\epsilon`$ with $`X`$ of size $`n\times p`$, centred columns, rank $`p`$, and $`n > p+1`$. The loss is Stein's loss, $`L(\delta,\sigma^2) = \delta/\sigma^2 - \log(\delta/\sigma^2) - 1`$. The usual estimator is $`\delta_U = \mathrm{RSS}/(n-p-1)`$, which is best equivariant and minimax.

**The estimators.** For $`0<a<p`$, Theorem 2.2 gives the generalized Bayes estimator under the prior $`(\beta'X'X\beta)^{-(p-a)/2}\sigma^{-2}`$:

```math
\delta^{GB}_a = \phi^{GB}_a(R^2)\,\frac{\mathrm{RSS}}{n-p-1},\qquad
\phi^{GB}_a(R^2)=\frac{n-p-1}{n-a-1}\,\frac{\int_0^1 t^{p/2-a/2-1}(1-t)^{a/2-1}(1-R^2t)^{(n-p-a-1)/2}dt}{\int_0^1 t^{p/2-a/2-1}(1-t)^{a/2-1}(1-R^2t)^{(n-p-a+1)/2}dt},
```

where $`R^2`$ is the coefficient of determination.

**The conjecture.** For $`a = 2`$ and for $`a(n,p)\le a<p`$, the estimator is minimax (the authors' 2006 paper). The authors then write: "we conjecture that $`\delta^{GB}_a`$ with any $`a\in(2,p)`$ is minimax."

## Result

The conjecture is false, and it fails for every number $`k=n-p-1\ge1`$ of residual degrees of freedom once $`p`$ is large. It already fails under normal errors, and the paper's class of scale mixtures of normals contains the normal.

Write $`\Delta(p,k,a)`$ for the risk of $`\delta^{GB}_a`$ minus the constant risk of $`\delta_U`$, at $`\beta=0`$, with normal errors. Since $`R(\delta_U)`$ is the minimax risk, $`\Delta>0`$ at a single point implies $`\sup R(\delta^{GB}_a)>R(\delta_U)`$, so $`\delta^{GB}_a`$ is not minimax.

**Theorem 1 (every number of residual degrees of freedom).** For all integers $`k\ge1`$, $`p\ge3`$ and every real $`a`$ with $`k+2<a<p`$,

```math
\Delta(p,k,a)\ \ge\ L(p,k,a):=-1+\log\frac{p+k-a}{k}-\log\!\big(7+3\sqrt{m}\big)-\tfrac12\log 2-\tfrac12\Big[\psi\big(\tfrac{p+k}{2}\big)-\psi\big(\tfrac{k}{2}\big)\Big],
```

where $`m=\frac{p-a}{a-k-2}`$ and $`\psi`$ is the digamma function.

Now let $`p\to\infty`$ with $`a/p\to c\in(0,1)`$. Then $`m\to(1-c)/c`$, and $`L = \tfrac12\log p + O(1)\to\infty`$.

**Corollary.** For every fixed $`k`$ and $`c\in(0,1)`$, $`\delta^{GB}_{a}`$ with $`a=\lfloor cp\rfloor`$ is not minimax once $`p`$ is large. The conjecture "$`\delta^{GB}_a`$ is minimax for every $`a\in(2,p)`$" therefore fails for every number of residual degrees of freedom.

With $`c=1/2`$, $`L>0`$ already holds at these values (`lower_bound.py`):

| $`k`$ | $`p\approx`$ |
|---|---|
| 1 | 21,700 |
| 3 | 26,400 |
| 10 | 66,600 |
| 100 | 609,000 |

The exact computations below show failure at much smaller $`p`$.

**Theorem 2 (explicit small cases).** For $`n=12`$, $`p=10`$, $`a=4`$ (so $`k=1`$),

```math
\Delta = 0.0146779614357735\ldots > 0 .
```

More small cases, each proved by a rigorous enclosure, are listed in the section "Small cases with several residual degrees of freedom" below.

## Proof of Theorem 1

Write $`r=R^2`$ and $`\varepsilon=1-r=S/(S+T)`$, where $`S=\mathrm{RSS}\sim\chi^2_k`$ and $`T\sim\chi^2_p`$ are independent at $`\beta=0`$ (take $`\sigma=1`$).

**Setup.** Define
- $`A=\frac{p-a}{2}`$, $`B=\frac a2`$, $`H=\frac{a-k-2}{2}>0`$;
- $`w(t)=t^{A-1}(1-t)^{B-1}`$;
- $`N(r)=\int_0^1w(t)(1-rt)^{-H-1}dt`$ and $`D(r)=\int_0^1w(t)(1-rt)^{-H}dt`$.

The exponents in (2.3) are $`(n-p-a\mp1)/2 = -H-1,\,-H`$. So $`\phi_a(r)=\frac{k}{p+k-a}\frac{N(r)}{D(r)}`$.

**Step 1 (identity).** $`N-D=r\int w\,t(1-rt)^{-H-1}=\frac rH D'(r)`$. Hence $`\frac ND=1+\frac rH(\log D)'(r)`$.

**Step 2 (log-convexity).** $`D`$ is a mixture of the log-convex functions $`r\mapsto(1-rt)^{-H}`$, so $`\log D`$ is convex on $`[0,1]`$. Here

```math
D(1)=\int t^{A-1}(1-t)^{k/2}dt=B(A,\tfrac k2+1)<\infty.
```

Convexity gives $`(\log D)'(r)\le\frac{\log D(1)-\log D(r)}{1-r}`$. With $`r\le1`$ this yields

```math
\frac ND\le1+\frac{\log(D(1)/D(r))}{H\varepsilon}.
```

**Step 3 (lower bound for $`D(r)`$).** Use $`1-rt\le 1-t+\varepsilon`$ and $`(1+x)^{-H}\ge e^{-Hx}`$. For $`0<x_0<1`$, restricting to $`1-t\ge x_0`$ gives

```math
D(r)\ge e^{-H\varepsilon/x_0}\int_{1-t\ge x_0}t^{A-1}(1-t)^{k/2}dt = e^{-H\varepsilon/x_0}D(1)\,P(\tau\le1-x_0),\qquad \tau\sim\mathrm{Beta}(A,\tfrac k2+1).
```

The density ratio against $`\mathrm{Beta}(A,1)`$ is nonincreasing, because $`\frac k2+1\ge1`$. So $`\tau`$ is stochastically below $`\mathrm{Beta}(A,1)`$, and

```math
P(\tau\le1-x_0)\ge(1-x_0)^A\ge e^{-Ax_0/(1-x_0)}.
```

Hence

```math
\log\frac{D(1)}{D(r)}\le\frac{H\varepsilon}{x_0}+\frac{Ax_0}{1-x_0}.
```

**Step 4 (choice of $`x_0`$).** Let $`q=\sqrt{H\varepsilon/A}`$.
- If $`q\le\frac12`$, take $`x_0=q`$. Then $`N/D\le1+1/q+2/q=1+3\sqrt{A/(H\varepsilon)}`$.
- If $`q>\frac12`$, take $`x_0=\frac12`$. Then $`N/D\le3+A/(H\varepsilon)<7`$.

In both cases

```math
\frac ND\le7+3\sqrt{X},\qquad X=\frac{A}{H\varepsilon}=m\Big(1+\frac TS\Big).
```

Since $`\sqrt{m(1+y)}\le\sqrt m(1+\sqrt y)`$, we get $`7+3\sqrt X\le(7+3\sqrt m)(1+\sqrt{T/S})`$. Together with $`(1+\sqrt y)^2\le2(1+y)`$,

```math
\log\phi_a\le\log\frac{k}{p+k-a}+\log(7+3\sqrt m)+\tfrac12\log2+\tfrac12\log\Big(1+\frac TS\Big).
```

A numerical spot check of the pointwise bound $`\phi_a\le\frac{k}{p+k-a}(7+3\sqrt X)`$ at 40 random $`(p,k,a,S,T)`$ gave a largest ratio $`\phi_a/\text{bound}`$ of 0.26.

**Step 5 (risk).** We have $`\Delta=E[(\phi_a-1)S/k-\log\phi_a]`$. Since $`\phi_a\ge0`$ and $`E[S]/k=1`$, it follows that $`\Delta\ge-1-E\log\phi_a`$. Finally

```math
E\log(1+T/S)=E\log(S+T)-E\log S=\psi(\tfrac{p+k}2)-\psi(\tfrac k2),
```

because $`S+T\sim\chi^2_{p+k}`$ and $`E\log\chi^2_\nu=\log2+\psi(\nu/2)`$. This proves $`\Delta\ge L`$.

The asymptotics follow from $`\psi(x)=\log x+O(1/x)`$. ∎

## Proof of Theorem 2

1. **Closed form.** Take $`n=12`$, $`p=10`$, $`a=4`$ and write $`s=\sqrt{1-R^2}\in(0,1]`$. The two integrals in (2.3) are elementary, and

```math
\phi^{GB}_4 = \frac{s+4}{3s^3+12s^2+16s+4}.
```

 This was checked symbolically (`scripts/phi4_closed_form.py`). It was also checked against direct numerical integration of the posterior, $`\delta = 1/E[\sigma^{-2}\mid y]`$ under the prior above, to 25 digits (`scripts/verify_phi.py`). That check confirms the printed formula (2.3) itself.

2. **Risk difference at $`\beta=0`$.** Put $`\sigma = 1`$ and $`k = n-p-1 = 1`$. At $`\beta=0`$, $`T=\|X(X'X)^{-1}X'(y-\bar y1_n)\|^2\sim\chi^2_p`$ and $`S=\mathrm{RSS}\sim\chi^2_k`$ are independent. So $`B=R^2=T/(T+S)\sim\mathrm{Beta}(p/2,k/2)`$ is independent of $`U=S+T\sim\chi^2_{n-1}`$, and $`S=(1-B)U`$. Then

```math
\Delta=R(\delta^{GB}_a)-R(\delta_U)=E\Big[(\phi(B)-1)\frac{S}{k}-\log\phi(B)\Big]
= \frac{n-1}{k}E[(\phi(B)-1)(1-B)] - E[\log\phi(B)].
```

 Here $`B\sim\mathrm{Beta}(5,1/2)`$, and in the variable $`s=\sqrt{1-B}`$ the density is $`(315/128)(1-s^2)^4`$ on $`(0,1)`$. So

```math
\Delta=\frac{315}{128}\int_0^1(1-s^2)^4\Big[11s^2(\phi(s)-1)-\log\phi(s)\Big]ds .
```

3. **Evaluation.** The integrand is analytic on a neighbourhood of $`[0,1]`$: the denominator $`3s^3+12s^2+16s+4`$ and $`s+4`$ stay positive there. Rigorous ball arithmetic (Arb, `scripts/arb_check.py`) gives

```math
\Delta\in[0.01467796143577354159941764626175631307 \pm 4\cdot 10^{-59}].
```

 Three independent checks agree:
 - plain 25-digit quadrature in the original variable (`scripts/d0.py`);
 - sympy numerical integration;
 - Monte Carlo over the exact joint law of $`(T,S)`$ in the regression model (`scripts/risk.py 12 10 4`, which gives $`0.0136\pm0.0013`$ at $`\beta=0`$, and $`+0.0046\pm0.0005`$ at $`a=6`$). ∎

## Small cases with several residual degrees of freedom

For even $`p`$ and $`a`$ and odd $`k=n-p-1`$, the same reduction makes $`\phi^{GB}_a`$ an exact rational function of $`s`$. This uses $`\int_0^1 t^e(1-Rt)^h\,dt=R^{-e-1}\sum_i\binom{e}{i}(-1)^i\frac{1-s^{2(h+i+1)}}{h+i+1}`$, where $`h`$ is a half-integer.

For each case below, Sturm counting shows that the numerator and denominator have no roots in $`[0,1]`$. Arb then encloses

```math
\Delta=\frac{\int_0^1(1-s^2)^{p/2-1}s^{k-1}\big[\tfrac{n-1}{k}(\phi(s)-1)s^2-\log\phi(s)\big]ds}{\int_0^1(1-s^2)^{p/2-1}s^{k-1}ds}
```

(`scripts/arb_general.py`). **Proved, each by a rigorous enclosure:** $`\delta^{GB}_a`$ is not minimax in the following cases.

| $`p`$ | $`k=n-p-1`$ | $`a`$ | $`\Delta`$ at $`\beta=0`$ |
|---|---|---|---|
| 10 | 1 | 4 | 0.0146780 |
| 10 | 3 | 4 | 0.000269268 |
| 40 | 3 | 14 | 0.183571 |
| 40 | 7 | 14 | 0.0979849 |
| 40 | 21 | 14 | 0.0287899 |
| 80 | 21 | 28 | 0.0795796 |
| 80 | 41 | 28 | 0.0359182 |
| 160 | 41 | 56 | 0.0890304 |
| 160 | 81 | 56 | 0.0397291 |

In every case tried with $`p\ge 2k`$ and $`a\approx p/3`$, the excess was positive. One more case, $`(p,k,a)=(400,101,140)`$, gives $`\Delta\in[0.095\pm0.0008]`$.

## Computed, not proved

- For $`n=12`$, $`p=10`$ the excess at $`\beta=0`$ is positive for roughly $`3.1<a<6.5`$ (`scripts/scan.py`). For $`(n,p)=(10,3)`$, $`(20,5)`$ and $`(30,10)`$, which have few regressors relative to residual degrees of freedom, it is negative at $`\beta=0`$ for every $`a`$ tried. Only $`\beta=0`$ was examined there.
- The Brewster–Zidek sufficient condition $`\phi_{BZ}\le\phi^{GB}_a\le1`$ fails numerically for many $`(n,p,a)`$.

## Remarks

- Heuristically (Laplace method), $`\phi_a\approx k/\sqrt{c(1-c)\,S\,p}`$. The estimator shrinks $`\delta_U`$ towards 0 by a factor of order $`p^{-1/2}`$, so its risk at $`\beta=0`$ grows like $`\tfrac12\log p`$. Exact values agree with this: ratio 0.90, 0.94, 0.97 at $`p = 400`$, 1600, 6400 with $`k=1`$, $`c=0.35`$.

## Consistency with the authors' theorem

The 2006 theorem (Maruyama–Strawderman, JSPI 136, 3822–3836) covers $`a(n,p)\le a<p`$. Our computations therefore imply $`a(12,10)>6.5`$ (and similar lower bounds in the other cases). The 2006 paper is behind the publisher's wall and was not read, so its bound $`a(n,p)`$ was not compared directly. Maruyama's follow-up arXiv 2603.00553 (2026) treats a different estimator from the 2006 paper (the "simple" Bayes estimator) and does not discuss this conjecture.

## Earlier claims

Sources searched:
- our repository and folders;
- the READMEs of 12fn/open-math-progress, MathNotSlop, kolinhuang0427/open-math-results and about 20 other claimant collections;
- Z. He's catalogue and DataCite;
- GitHub issues, repositories and code;
- OpenAlex citers of both versions: three, including Kourouklis arXiv 2610.13460, which does not treat the conjecture.

Nothing was found that settles this conjecture. Z. He's Zenodo records 24803514, 24799272 and 24799249 concern a different problem: Maruyama–Strawderman's *predictive density* questions.

The thesis and journal literature on variance estimation after 2013 was not searched exhaustively.

## Files

- `scripts/phi4_closed_form.py`: closed form of $`\phi^{GB}_4`$.
- `scripts/verify_phi.py`: formula (2.3) against the posterior integral.
- `scripts/arb_check.py`: rigorous enclosure of $`\Delta`$ for the main example (needs `python-flint`).
- `lean/`: Lake project, complete Lean proof of Theorem 1 (see the Lean section).
- `scripts/lower_bound.py`: evaluates the bound $`L(p,k,a)`$ of Theorem 1 and the first $`p`$ with $`L>0`$.
- `scripts/arb_general.py`: exact $`\phi`$ and rigorous $`\Delta`$ for even $`p`$, even $`a`$, odd $`k`$ (usage: `python3 arb_general.py p k a`).
- `scripts/rig.py`: the closed form again, with a quadrature check.
- `scripts/d0.py`, `scripts/scan.py` (arguments n, p and the number of values of a, such as `12 10 20`): quadrature of the risk difference at $`\beta=0`$ for general $`(n,p,a)`$.
- `scripts/risk.py` (arguments n, p, a): Monte Carlo risk difference for $`\xi=\beta'X'X\beta/\sigma^2\ge0`$.

## Lean

**Complete for Theorem 1** (in the form below). The Lean project in `lean/` (10 files, about 1,200 lines, Lean 4.36 with Mathlib; clean build about 1 minute; standard axioms only, checked by `lean/Check.lean`) proves:

**`MS.maruyama_strawderman_not_minimax`.** For every $`k\ge1`$ there is $`P`$ such that for every $`p\ge P`$, with $`n=p+k+1`$ and $`a=p/2`$, and for every subspace $`W\subseteq\mathbb R^n`$ containing $`1_n`$ with $`\dim W=p+1`$ (the span of $`1_n`$ and $`p`$ linearly independent regressors), every mean $`m\in W`$ (that is, every $`\alpha 1_n+X\beta`$) and every $`\sigma>0`$:

```math
R(\delta_U;m,\sigma)\ <\ R(\delta^{GB}_a;0,1).
```

Here $`y=m+\sigma\varepsilon`$ with $`\varepsilon`$ standard Gaussian on $`\mathbb R^n`$ (Mathlib's `stdGaussian`); RSS, $`R^2=1-\mathrm{RSS}/\|y-\bar y1_n\|^2`$, $`\delta_U=\mathrm{RSS}/(n-p-1)`$ and $`\delta^{GB}_a=\phi^{GB}_a(R^2)\,\mathrm{RSS}/(n-p-1)`$ are defined from orthogonal projections, $`\phi^{GB}_a`$ literally by (2.3), and $`R`$ is the Stein-loss risk. So the maximum risk of $`\delta^{GB}_a`$ exceeds the maximum risk of $`\delta_U`$, and $`\delta^{GB}_a`$ is not minimax.

Supporting results: `MS.phi_bounds` ($`c\le\phi^{GB}_a\le c(13+6/\sqrt{H(1-R^2)/A})`$), `MS.risk_bound` (explicit lower bound for the risk difference over any positive $`S,T`$ with $`ES=k`$, $`ET=p`$), `MS.maruyama_strawderman_fails`, and the Gaussian facts in `MS/Gauss.lean` ($`\langle u,\varepsilon\rangle\sim N(0,1)`$ for unit $`u`$, $`E\|P_U\varepsilon\|^2=\dim U`$, integrability of $`\log Z^2`$).

The Lean route avoids derivatives. Steps 1 and 2 of the hand proof are replaced by two integral inequalities: $`D(r')\ge D(r)+H(r'-r)M(r)`$ with $`M(r)=\int w\,t(1-rt)^{-H-1}`$ (Bernoulli's inequality), and monotonicity of $`M/D`$ in $`r`$ (Chebyshev's correlation inequality). Telescoping from $`r`$ to 1 in $`\lceil H\varepsilon M/D\rceil+1`$ steps gives $`H\varepsilon\,(M/D)/2\le H\varepsilon/x_0-A\log(1-x_0)`$, which Step 3 bounds. The constants are weaker than 7 and 3, which does not matter for the conclusion. The Gaussian part uses $`E\,S=k`$, $`E\,T=p`$ and $`E\log S\ge E\log Z^2`$ (a universal constant), via $`S\ge\langle u,\varepsilon\rangle^2`$ for a unit $`u\perp W`$; independence of $`S`$ and $`T`$ is not used.

Not in Lean: the explicit thresholds in the table after Theorem 1 (the Lean $`P`$ is not computed), and Theorem 2, which rests on an interval-arithmetic computation.
