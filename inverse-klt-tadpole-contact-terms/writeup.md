# Closed form for the tadpole contact terms of the inverse KLT integrand

**AI-assisted proof (Claude)**

**Lean status:** Theorem 1 (the paper's conjecture (4.57) with its closed form) is complete in Lean. Theorem 2 is by hand only.

## The question

Bartsch, Kampf, Novotný and Trnka, "A Surface Integrand for the Inverse KLT Kernel", arXiv 2602.15102 (JHEP 10 (2026) 099), define loop-level contact terms $`\kappa_{L,n}`$ ($`L\ge0`$ loops, $`n\ge1`$ points) of the inverse KLT integrand by the recursion (their eq. (4.53), repeated as (B.1))
$$\kappa_{L,n}=\sum_{l=0}^{L}\sum_{k=1}^{n}\kappa_{l,k}\,\kappa_{L-l,n-k+1}+\kappa_{L-1,n+1},$$
with tree data $`\kappa_{0,2k+1}=C_{k-1}`$, $`\kappa_{0,2k}=0`$ (generating function $`\mathcal L_0'=\tfrac12(1-\sqrt{1-4\phi^2})`$). They write that the tadpole terms "cannot be fixed ... in a closed form" and **conjecture** (eq. (4.57)), from data to $`L=22`$,
$$\kappa_{2l,1}=\frac12\,\frac{3^l}{4l-1}\,C_{2l}\qquad(l\ge1),\qquad K_1(\hbar)=\sum_{l\ge1}\kappa_{2l,1}\hbar^{2l}=\frac12+\frac{(1-x)^{3/2}-(1+x)^{3/2}}{6x},\ x=4\sqrt3\,\hbar .$$
They also conjecture (eq. (4.58)) $`\kappa_{L,n}=\frac{1}{L!}4^{\lfloor (L-1)/2\rfloor}P_L(n)\,C_{\lfloor (n-1)/2\rfloor}`$ for $`L+n`$ odd, with $`P_L`$ an integer polynomial of degree $`L`$.

## Result

**Theorem 1.** Conjecture (4.57) holds for every $`l\ge1`$, together with its closed form for $`K_1(\hbar)`$ (and $`\kappa_{L,1}=0`$ for odd $`L`$). Complete in Lean.

**Theorem 2 (part of (4.58)).** For each $`L\ge1`$ there is a polynomial $`P_L\in\mathbb Q[n]`$, monic of degree exactly $`L`$, with $`\kappa_{L,n}=\frac1{L!}4^{\lfloor (L-1)/2\rfloor}P_L(n)\,C_{\lfloor (n-1)/2\rfloor}`$ for all $`n\ge1`$ with $`L+n`$ odd. By hand only. **Not proved:** that $`P_L`$ has integer coefficients (checked exactly for $`L\le22`$).

## Proof (Brown–Tutte quadratic method)

Let $`R=\mathbb Q[[\hbar]]`$ and $`G=\sum_{L\ge0,n\ge1}\kappa_{L,n}\hbar^L\phi^{n-1}\in R[[\phi]]`$, $`G_0=G|_{\phi=0}=\sum_L\kappa_{L,1}\hbar^L`$. The tree recursion includes the source $`\phi^2`$ (the 3-point vertex), and comparing coefficients of $`\hbar^L\phi^n`$ ($`n\ge1`$) shows that the recursion is equivalent to
$$\phi G=\phi G^2+\phi^3+\hbar\,(G-G_0),$$
together with $`G(0,0)=0`$; conversely this equation and $`G(0,0)=0`$ determine all $`\kappa_{L,n}`$ (lexicographic induction on $`(L,n)`$). Multiplying by $`4\phi`$ and completing the square, with $`W=2\phi G-\phi+\hbar`$:
$$W^2=P(\phi):=-4\phi^4+\phi^2+(4\hbar G_0-2\hbar)\phi+\hbar^2 .$$

**Step 1 (discriminant).** Let $`P'=dP/d\phi`$. There are polynomials $`A,B\in\mathbb Z[\hbar,G_0][\phi]`$ with $`AP+BP'=\mathrm{Res}_\phi(P,P')=1024\,\hbar^2\,D(G_0)`$, where
$$D(y)=64\hbar^4+\hbar^2\,(432y^4-864y^3+504y^2-72y-1)+y-y^2 .$$
Since $`P=W^2`$ and $`P'=2WW'`$ in $`R[[\phi]]`$, the constant $`c=1024\hbar^2D(G_0)\in R`$ is a multiple of $`W`$: $`c=W\,(AW+2BW')`$.

**Step 2 ($`W`$ divides no nonzero constant).** Modulo $`\hbar`$, $`W\equiv-\phi\,(1-2G)`$ and $`1-2G`$ is a unit, so $`W\cdot V=c`$ forces $`c\equiv0`$ and $`V\equiv0 \pmod\hbar`$; dividing by $`\hbar`$ and repeating shows $`c\in\bigcap_k\hbar^kR=0`$. Hence $`D(G_0)=0`$.

**Step 3 (uniqueness).** $`D(y_1)-D(y_2)=(y_1-y_2)\,(1-y_1-y_2+\hbar^2(\dots))`$; for $`y_i\in\hbar R`$ the second factor is a unit. So $`G_0`$ is the unique series with zero constant term and $`D(G_0)=0`$.

**Step 4 (the closed form satisfies it).** With $`a=\sqrt{1+x}`$, $`b=\sqrt{1-x}`$ and $`x^2=48\hbar^2`$, put $`g=\tfrac12+(b^3-a^3)/(6x)`$. Using only $`a^2=1+x`$, $`b^2=1-x`$, one checks $`D(g)=0`$ (a polynomial identity); $`g`$ has zero constant term. Its coefficients are $`[\hbar^{2l}]g=-\tfrac13\binom{3/2}{2l+1}48^l=\tfrac12\,3^lC_{2l}/(4l-1)`$. Hence $`G_0=g`$.

(Equivalently: the series root $`\Phi`$ of $`2\phi G=\phi-\hbar`$ is a double root of $`P`$, giving $`\Phi^2-12\Phi^4=\hbar^2`$ and $`G_0=\tfrac12+(16\Phi^3-2\Phi)/(4\hbar)`$; $`\Phi=(a-b)/(4\sqrt3)`$.)

## Proof of Theorem 2 (by hand)

By Steps 1–4, $`P(\phi)=(\phi-\Phi)^2Q(\phi)`$ with $`Q=1-4\phi^2-8\Phi\phi-12\Phi^2`$, where $`\Phi\in\hbar\mathbb Q[[\hbar]]`$, $`\Phi=\hbar+O(\hbar^3)`$, solves $`\Phi^2-12\Phi^4=\hbar^2`$. Since $`W^2=(\phi-\Phi)^2Q`$ in a domain and $`W\equiv-\phi \pmod{\hbar,\phi^2}`$, $`W=-(\phi-\Phi)\sqrt Q`$, so
$$G=\frac{(\phi-\hbar)-(\phi-\Phi)\sqrt Q}{2\phi}.$$
Put $`s=\sqrt{1-4\phi^2}`$ and $`\varepsilon=4\Phi(2\phi+3\Phi)`$, so $`\sqrt Q=\sum_j\binom{1/2}{j}(-\varepsilon)^js^{1-2j}`$, and $`[\hbar^M]\varepsilon^j`$ is a polynomial in $`\phi`$ of degree $`\le j`$ that vanishes for $`j>M`$. Taking $`[\hbar^L]`$ ($`L\ge2`$) gives $`G_L=A_L(\phi)/s^{2L-1}`$ with $`A_L`$ a polynomial of degree $`\le 2L-1`$ and parity $`e=L\bmod 2`$, i.e. $`G_L=\phi^eN_L(\phi^2)(1-4\phi^2)^{-(L-1/2)}`$ with $`\deg N_L\le L-1`$ (this matches the paper's listed $`\mathcal L'_2,\dots,\mathcal L'_6`$).

Write $`n-1=2c+e`$, so $`C_{\lfloor(n-1)/2\rfloor}=C_c`$. From $`[t^m](1-4t)^{-(L-1/2)}=4^m(L-\tfrac12)_m/m!`$ one gets
$$[t^m](1-4t)^{-(L-1/2)}=C_m\,(m+1)\prod_{i=1}^{L-1}(2m+2i-1)\cdot\frac{2^{L-1}(L-1)!}{(2L-2)!},$$
and $`C_{c-i}=C_c\prod_{r=1}^{i}\frac{c-r+2}{2(2c-2r+1)}`$. For $`i\le L-1`$ the odd factors $`2c-2r+1`$ ($`r\le i`$) cancel against the product, so each term $`N_{L,i}[t^{c-i}](\dots)`$ is $`C_c`$ times a polynomial in $`c`$ of degree $`L`$ (vanishing for $`0\le c<i`$, where the coefficient is $`0`$). Hence $`\kappa_{L,n}/C_c`$ is a polynomial of degree $`\le L`$ in $`c`$, hence in $`n`$. Its $`c^L`$ coefficient is $`N_L(\tfrac14)\cdot4^{L-1}(L-1)!/(2L-2)!`$. At $`s=0`$ only $`j=L`$ survives in $`A_L`$, and $`[\hbar^L]\varepsilon^L=(8\phi)^L`$, giving $`N_L(\tfrac14)=2^e\cdot(-\tfrac12)(-4)^L\binom{1/2}{L}`$. Together this gives the $`n^L`$ coefficient $`2^{L-2+e}/L!=4^{\lfloor(L-1)/2\rfloor}/L!`$, so $`P_L`$ is monic of degree exactly $`L`$. ($`L=1`$: $`G_1=(s^{-1}-1)/(2\phi)`$ gives $`P_1=n-1`$ directly.)

## Lean

Complete: [lean/Main.lean](lean/Main.lean), 512 lines, no `sorry`, standard axioms only, about 25 s with Lean 4 and Mathlib.

- `kap L n` is defined by the paper's recursion (4.53) itself, with $`\kappa_{-1,\cdot}=0`$ and the cubic seed $`+1`$ at $`(L,n)=(0,3)`$; `contRec` states the recursion exactly as printed for $`L\ge1`$, `contRec_tree` its tree level, and `tree_catalan` proves that the seed gives the paper's tree data $`\kappa_{0,2k+3}=C_k`$ (via Mathlib's Catalan series).
- `kap_even`: $`\kappa_{L,n}=0`$ when $`L+n`$ is even (the paper's pattern (4.51)).
- `funeq`: the functional equation in $`\mathbb Q[[\hbar]][[\phi]]`$; `D_G0`: $`D(\hbar,G_0)=0`$ (Bezout identity, formal derivative, the $`\hbar`$-adic divisibility lemma); `D_unique`: uniqueness.
- `closed_form_x`: with $`a=(1+x)^{1/2}`$ and $`b=(1-x)^{1/2}`$ Mathlib binomial series, $`6x\,\tilde K_1(x)=3x+b^3-a^3`$, where $`\tilde K_1(x)=K_1(x/(4\sqrt3))`$ is formed as $`\gamma(x^2/48)`$ and `G0_eq` says $`K_1(\hbar)=\gamma(\hbar^2)`$. This is the paper's closed form $`K_1=\tfrac12+((1-x)^{3/2}-(1+x)^{3/2})/(6x)`$.
- `K1conj`: $`\kappa_{2l,1}=\tfrac12\,\tfrac{3^l}{4l-1}\,C_{2l}`$ for $`l\ge1`$; `K1_odd`: $`\kappa_{2l+1,1}=0`$.

## Checks

`check.py` runs the paper's recursion exactly: (4.57) holds for $`l\le11`$ ($`L\le22`$, the paper's range), and the paper's listed values $`1,9,162,3861,107406,3296538,108314820`$ appear. `check_PL.py`: (4.58) with integer monic $`P_L`$ of degree $`L`$ holds for $`L\le22`$; the fitted $`P_2,\dots,P_6`$ agree with the paper's.

## Earlier work and search

The method is Tutte's quadratic method (Brown's form) for equations with one catalytic variable. The sequence $`1,9,162,3861,\dots`$ is not in the OEIS (searched 29 Dec 2026), also not as $`2\kappa`$ or $`\kappa/3^l`$-type variants. We found no earlier proof. Searched on 29 Dec 2026: GitHub issues, READMEs and code (arXiv id, "inverse KLT", "KLT integrand", "tadpole contact terms", authors), indexes of AI-written preprints and results, DataCite, arXiv, and the full text of the 7 citing papers known to OpenAlex (Li–Rodina 2604.01133 and 2610.01775, Li–Rodina–Wang 2611.06810, Rodina 2611.14359 and 2611.24897, Kampf–Novotný–Podivín–Stalknecht 2611.18836, and one journal article). None of them proves (4.57) or (4.58). arXiv has only v1 of the paper.
