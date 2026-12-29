# Closed form for the tadpole contact terms of the inverse KLT integrand

**AI-assisted proof (Claude)**

**Lean status:** Theorem 1 (the paper's conjecture (4.57) with its closed form) is complete in Lean. Theorem 2 (the paper's conjecture (4.58)) is proved by hand only, not in Lean.

## The question

Bartsch, Kampf, Novotný and Trnka, "A Surface Integrand for the Inverse KLT Kernel", arXiv 2602.15102 (JHEP 10 (2026) 099), define loop-level contact terms $`\kappa_{L,n}`$ ($`L\ge0`$ loops, $`n\ge1`$ points) of the inverse KLT integrand by the recursion (their eq. (4.53), repeated as (B.1))
$$\kappa_{L,n}=\sum_{l=0}^{L}\sum_{k=1}^{n}\kappa_{l,k}\,\kappa_{L-l,n-k+1}+\kappa_{L-1,n+1},$$
with tree data $`\kappa_{0,2k+1}=C_{k-1}`$, $`\kappa_{0,2k}=0`$ (generating function $`\mathcal L_0'=\tfrac12(1-\sqrt{1-4\phi^2})`$). They write that the tadpole terms "cannot be fixed ... in a closed form" and **conjecture** (eq. (4.57)), from data to $`L=22`$,
$$\kappa_{2l,1}=\frac12\,\frac{3^l}{4l-1}\,C_{2l}\qquad(l\ge1),\qquad K_1(\hbar)=\sum_{l\ge1}\kappa_{2l,1}\hbar^{2l}=\frac12+\frac{(1-x)^{3/2}-(1+x)^{3/2}}{6x},\ x=4\sqrt3\,\hbar .$$
They also conjecture (eq. (4.58)) $`\kappa_{L,n}=\frac{1}{L!}4^{\lfloor (L-1)/2\rfloor}P_L(n)\,C_{\lfloor (n-1)/2\rfloor}`$ for $`L+n`$ odd, with $`P_L`$ an integer polynomial of degree $`L`$.

## Result

**Theorem 1.** Conjecture (4.57) holds for every $`l\ge1`$, together with its closed form for $`K_1(\hbar)`$ (and $`\kappa_{L,1}=0`$ for odd $`L`$). Complete in Lean.

**Theorem 2.** Conjecture (4.58) holds: for each $`L\ge1`$ there is $`P_L\in\mathbb Z[n]`$, monic of degree exactly $`L`$, with $`\kappa_{L,n}=\frac1{L!}4^{\lfloor (L-1)/2\rfloor}P_L(n)\,C_{\lfloor (n-1)/2\rfloor}`$ for all $`n\ge1`$ with $`L+n`$ odd. Proof by hand, with an explicit formula for $`P_L`$ (checked against the recursion for $`L\le22`$). Not in Lean.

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

Notation: $`s=\sqrt{1-4\phi^2}`$, $`t=\phi^2`$, $`e=L\bmod2`$, and for $`n\equiv L+1 \pmod 2`$ write $`n-1=2c+e`$ and $`m=n-1-e=2c`$; so $`C_{\lfloor(n-1)/2\rfloor}=C_c`$ and $`\mathbb Z[m]=\mathbb Z[n]`$. Put $`f=\lfloor(L-1)/2\rfloor`$, so $`2f=L-2+e`$.

**Step A (the full solution).** Let $`\Phi\in\hbar\mathbb Q[[\hbar]]`$ be the series with $`\hbar=\Phi\sqrt{1-12\Phi^2}`$, i.e. $`\Phi^2-12\Phi^4=\hbar^2`$, $`\Phi=\hbar+6\hbar^3+\dots`$ (explicitly $`\Phi=\hbar\sqrt{C(12\hbar^2)}`$ with $`C`$ the Catalan series). The series $`y=\tfrac12+(16\Phi^3-2\Phi)/(4\hbar)`$ lies in $`\hbar\mathbb Q[[\hbar]]`$, and $`D(y)=0`$: clearing denominators and reducing with $`\hbar^2=\Phi^2-12\Phi^4`$ gives $`0`$ (sympy). By Step 3, $`G_0=y`$, i.e. $`4\hbar G_0-2\hbar=16\Phi^3-2\Phi`$. Expanding then gives, coefficient by coefficient in $`\phi`$, $`P(\phi)=(\phi-\Phi)^2Q`$ with
$$Q=1-4\phi^2-8\Phi\phi-12\Phi^2=s^2-4\Phi(2\phi+3\Phi)$$
($`\phi^0`$: $`\Phi^2(1-12\Phi^2)=\hbar^2`$; $`\phi^1`$: $`-2\Phi+16\Phi^3`$; $`\phi^2`$: $`1`$; $`\phi^3`$: $`0`$; $`\phi^4`$: $`-4`$). The constant term of $`Q`$ is $`1-12\Phi^2\equiv1\pmod\hbar`$, so $`Q`$ has a square root $`\sqrt Q\in\mathbb Q[[\hbar]][[\phi]]`$ with $`\sqrt Q\equiv1\pmod{\hbar,\phi}`$; concretely $`\sqrt Q=\sum_j\binom{1/2}{j}(-4\Phi(2\phi+3\Phi))^js^{1-2j}`$, which converges $`\hbar`$-adically. As $`\mathbb Q[[\hbar]][[\phi]]`$ is a domain and $`W^2=P`$, $`W=\pm(\phi-\Phi)\sqrt Q`$. Modulo $`\hbar`$, $`W=2\phi G-\phi\equiv-\phi s`$ (tree level, $`G\equiv(1-s)/(2\phi)`$) while $`(\phi-\Phi)\sqrt Q\equiv\phi s`$, so $`W=-(\phi-\Phi)\sqrt Q`$.

**Step B (derivative in $`\hbar`$).** $`\partial_\Phi W=\sqrt Q+(\phi-\Phi)(4\phi+12\Phi)/\sqrt Q=(1-24\Phi^2)/\sqrt Q`$ and $`d\hbar/d\Phi=(1-24\Phi^2)/\sqrt{1-12\Phi^2}`$, so
$$\partial_\hbar W=\sqrt{1-12\Phi^2}\;Q^{-1/2},\qquad Q^{-1/2}=\sum_{j\ge0}\binom{2j}{j}\Phi^j(2\phi+3\Phi)^j s^{-1-2j}.$$
Since $`W=2\phi G-\phi+\hbar`$, for $`L\ge2`$: $`2\phi\,L\,G_L=[\hbar^{L-1}]\,\partial_\hbar W`$. (The series for $`Q^{-1/2}`$ converges $`\hbar`$-adically because $`\Phi\in\hbar\mathbb Q[[\hbar]]`$; it is $`(1-u)^{-1/2}s^{-1}=\sum_j\binom{2j}{j}(u/4)^js^{-1}`$ with $`u=4\Phi(2\phi+3\Phi)/s^2`$.)

**Step C (Lagrange inversion).** With $`\Phi=\hbar\,\psi(\Phi)`$, $`\psi=(1-12\Phi^2)^{-1/2}`$, Lagrange's formula $`[\hbar^N]F(\Phi)=[\Phi^N]F\psi^N(1-\Phi\psi'/\psi)`$ gives
$$[\hbar^{L-1}]\sqrt{1-12\Phi^2}\,\Phi^p=c_{L,r}:=[x^r](1-12x)^{-L/2}(1-24x),\qquad r=\tfrac{L-1-p}2 .$$
Expanding $`(2\phi+3\Phi)^j`$ by $`b`$ (the number of factors $`2\phi`$; $`p=2j-b`$):
$$\frac{L!}{4^f}G_L=\frac{(L-1)!}{2\cdot4^f}\sum_{j,b}\binom jb2^b3^{j-b}c_{L,r}\binom{2j}{j}\,\phi^{b-1}s^{-1-2j},\qquad 0\le b\le j,\ r=\tfrac{L-1-2j+b}2\in\mathbb Z_{\ge0}.$$
So $`j\le L-1`$, $`2j-b\le L-1`$, and $`b\equiv e+1 \pmod 2`$.

**Step D (each term as a polynomial in $`m`$).** For $`b\ge1`$ write $`b-1=e+2k`$ ($`0\le k\le j`$). From $`[t^q](1-4t)^{-1/2-j}=\binom{2q+2j}{q+j}\binom{q+j}{j}/\binom{2j}{j}`$:
$$\binom{2j}{j}\frac{[\phi^{2c+e}]\,\phi^{b-1}s^{-1-2j}}{C_c}=\frac{2^{\,j-2k-1}}{j!}\,(m+2)\,m(m-2)\cdots(m-2k+2)\prod_{i=1}^{j-k}(m+2i-1).$$
The terms with $`b=0`$ (only for odd $`L`$) carry $`\phi^{-1}`$; their constants cancel in the sum, and $`(s^{-1-2j}-1)/\phi=\phi\,\big(4\sum_{i=0}^{j}s^{-1-2i}-2C(t)\big)`$ ($`C`$ the Catalan series), with $`[\phi^{2c+1}]\,\phi s^{-1-2i}/C_c=(m+2)\prod_{i'=1}^{i}(m+2i'-1)/(2(2i-1)!!)`$ and $`[\phi^{2c+1}]\,\phi C(t)/C_c=1`$.
For $`0\le c<k`$ the coefficient is $`0`$ (negative power of $`t`$), and so is the right side, since $`m(m-2)\cdots(m-2k+2)`$ vanishes at $`m=2c`$. Hence $`P_L(n)`$ is an explicit sum over $`(j,b)`$ of polynomials in $`m`$. The script `check_formula.py` evaluates this sum and matches the recursion for $`L\le22`$.

**Step E (each term lies in $`\mathbb Z[m]`$).** For $`b\ge1`$ the scalar in front of the monic integer polynomial is
$$\sigma=\frac{(L-1)!}{j!}\binom jb\,3^{j-b}\,c_{L,r}\,2^{\,j+1-L}.$$
*Odd primes:* $`(L-1)!/j!\in\mathbb Z`$; and $`c_{L,r}\in\mathbb Z[\tfrac12]`$, since $`12^q\binom{-L/2}{q}=\pm6^q\prod_{i<q}(L+2i)/q!`$ and a product of $`q`$ terms of an arithmetic progression of step 2 is divisible by the odd part of $`q!`$.
*The prime 2:* put $`N=j-b`$, so $`L-1=b+2N+2r`$ and $`L-1-j=N+2r`$. If $`L`$ is even, $`v_2(c_{L,r})\ge2r`$. If $`L`$ is odd, $`c_{L,r}=A_{r-1}\cdot6(L-2r-2)/r`$ with $`A_q=12^q(L/2)_q/q!`$, so $`v_2(c_{L,r})\ge r-v_2(r!)`$ (also for $`r=0`$). In both cases (writing $`\frac{(L-1)!}{j!}\binom jb=\frac{(b+2N+2r)!}{b!\,N!}`$)
$$v_2(\sigma)\ \ge\ v_2\!\Big(\frac{(b+2N+2r)!}{b!\,N!\,r!}\Big)+r-(N+2r)\ \ge\ v_2\!\Big(\frac{(2N+2r)!}{(N+r)!}\Big)-(N+r)=0,$$
using $`\frac{(b+2N+2r)!}{b!\,N!\,r!}=\binom{b+2N+2r}{b}\binom{N+r}{N}\frac{(2N+2r)!}{(N+r)!}`$ and $`v_2((2M)!/M!)=M`$.
For $`b=0`$ ($`L`$ odd, $`L-1=2j+2r`$) the scalars are $`\frac{(L-1)!}{(2i-1)!!}\binom{2j}{j}3^jc_{L,r}4^{-f}`$ and $`-\frac{(L-1)!}{4^f}\binom{2j}j3^jc_{L,r}`$. Here $`(2i-1)!!\mid(L-1)!`$ as $`2i-1\le L-2`$, and $`v_2((L-1)!)+v_2\binom{2j}{j}+v_2(c_{L,r})\ge(L-1-s_2(j+r))+s_2(j)+s_2(r)\ge L-1=2f`$, with $`s_2`$ the binary digit sum.
So $`P_L\in\mathbb Z[m]=\mathbb Z[n]`$.

**Step F (degree and leading coefficient).** Each term has degree $`\le j+1\le L`$ in $`m`$, with degree $`L`$ only for $`j=b=L-1`$ (so $`r=0`$), whose scalar is $`1`$. So $`P_L`$ is monic of degree exactly $`L`$. (For $`L=1`$, $`G_1=(s^{-1}-1)/(2\phi)`$ gives $`P_1=n-1`$ directly.) This agrees with a second count from $`G_L=\phi^eN_L(t)(1-4t)^{-(L-1/2)}`$.

The termwise integrality in Step E was also confirmed by computer for every $`(j,b)`$ term with $`L\le16`$.

## Lean

Theorem 1 is complete in Lean; Theorem 2 is not in Lean. [lean/Main.lean](lean/Main.lean), 512 lines, no `sorry`, standard axioms only, about 25 s with Lean 4 and Mathlib.

- `kap L n` is defined by the paper's recursion (4.53) itself, with $`\kappa_{-1,\cdot}=0`$ and the cubic seed $`+1`$ at $`(L,n)=(0,3)`$; `contRec` states the recursion exactly as printed for $`L\ge1`$, `contRec_tree` its tree level, and `tree_catalan` proves that the seed gives the paper's tree data $`\kappa_{0,2k+3}=C_k`$ (via Mathlib's Catalan series).
- `kap_even`: $`\kappa_{L,n}=0`$ when $`L+n`$ is even (the paper's pattern (4.51)).
- `funeq`: the functional equation in $`\mathbb Q[[\hbar]][[\phi]]`$; `D_G0`: $`D(\hbar,G_0)=0`$ (Bezout identity, formal derivative, the $`\hbar`$-adic divisibility lemma); `D_unique`: uniqueness.
- `closed_form_x`: with $`a=(1+x)^{1/2}`$ and $`b=(1-x)^{1/2}`$ Mathlib binomial series, $`6x\,\tilde K_1(x)=3x+b^3-a^3`$, where $`\tilde K_1(x)=K_1(x/(4\sqrt3))`$ is formed as $`\gamma(x^2/48)`$ and `G0_eq` says $`K_1(\hbar)=\gamma(\hbar^2)`$. This is the paper's closed form $`K_1=\tfrac12+((1-x)^{3/2}-(1+x)^{3/2})/(6x)`$.
- `K1conj`: $`\kappa_{2l,1}=\tfrac12\,\tfrac{3^l}{4l-1}\,C_{2l}`$ for $`l\ge1`$; `K1_odd`: $`\kappa_{2l+1,1}=0`$.

## Checks

`check.py` runs the paper's recursion exactly: (4.57) holds for $`l\le11`$ ($`L\le22`$, the paper's range), and the paper's listed values $`1,9,162,3861,107406,3296538,108314820`$ appear. `check_PL.py` (interpolation) and `check_formula.py` (the explicit formula of Steps C-D): (4.58) with integer monic $`P_L`$ of degree $`L`$ holds for $`L\le22`$; the fitted $`P_2,\dots,P_6`$ agree with the paper's.

## Earlier work and search

The method is Tutte's quadratic method (Brown's form) for equations with one catalytic variable. The sequence $`1,9,162,3861,\dots`$ is not in the OEIS (searched 29 Dec 2026), also not as $`2\kappa`$ or $`\kappa/3^l`$-type variants. We found no earlier proof. Searched on 29 Dec 2026: GitHub issues, READMEs and code (arXiv id, "inverse KLT", "KLT integrand", "tadpole contact terms", authors), indexes of AI-written preprints and results, DataCite, arXiv, and the full text of the 7 citing papers known to OpenAlex (Li–Rodina 2604.01133 and 2610.01775, Li–Rodina–Wang 2611.06810, Rodina 2611.14359 and 2611.24897, Kampf–Novotný–Podivín–Stalknecht 2611.18836, and one journal article). None of them proves (4.57) or (4.58). arXiv has only v1 of the paper.
