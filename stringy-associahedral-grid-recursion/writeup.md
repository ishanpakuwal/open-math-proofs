# The stringy recursion for the inverse KLT kernel holds for all n

**AI-assisted proof (Claude)**

**Lean: not complete.** The recursion is proved in Lean for Mizera's published diagram formula. That this formula equals the inverse KLT kernel is Mizera's theorem (arXiv 1706.08527, Lemma 1), cited, not proved.

## The question

Bartsch, Kampf, Podivín and Stalknecht, "Positive Geometry for Stringy Scalar Amplitudes", arXiv 2508.20161 (Phys. Rev. Lett. 136, 011601 (2026)), End Matter, eq. (37), propose a recursion for the diagonal entries $`m_n^{\alpha'}=m_n^{\alpha'}(\mathbb 1|\mathbb 1)`$ of the inverse string KLT kernel:

$$m_n^{\alpha'}=\sum_{i=4}^{n} m^{\alpha'}(1,2,3,i)\,\Big[m^{\alpha'}(2,3,\dots,i)\;m^{\alpha'}(i,i+1,\dots,n,1,2)\Big]_{X_{2j}\to X_{2j}-X_{2i}} .$$

Their derivation from the associahedral grid gives the right-hand side, but whether it equals $`m_n^{\alpha'}`$ (with all its contact terms) is left as an observation: "It is a small miracle that all the spurious poles ... conspire to give exactly all the contact terms of $`m_n^{\alpha'}`$. We have verified this statement explicitly up to $`n=10`$."

## Result

**Theorem.** The recursion holds for every $`n\ge 4`$, as an identity of meromorphic functions of the planar variables $`X_{ab}`$.

## Set-up

Write $`u_{ab}=\cot(\pi\alpha' X_{ab})=1/\tan(\pi\alpha'X_{ab})`$. For a polygon $`p=(p_0,\dots,p_{m-1})`$ of distinct labels, let $`m(p)`$ be Mizera's diagram sum (arXiv 1610.04230, Section 2.2; the rule used in 2508.20161, Section IB): the sum over all dissections of the polygon into cells with an odd number of vertices, each chord $`ab`$ giving $`u_{ab}`$ and each $`(2k+1)`$-gon cell giving the Catalan number $`C_{k-1}`$. So $`m(\text{triangle})=1`$, $`m(1234)=u_{13}+u_{24}`$, $`m(12345)=\sum_{\rm cyc}u_{13}u_{14}+1`$, matching the paper's examples. The shift $`X_{2j}\to X_{2j}-X_{2i}`$ turns $`u_{2j}`$ into
$$v^{(i)}_{j}=\cot\big(\pi\alpha'(X_{2j}-X_{2i})\big)=\frac{u_{2j}u_{2i}+1}{u_{2i}-u_{2j}} .$$
So the theorem is the rational identity
$$m(1,\dots,n)=\sum_{i=4}^n (u_{13}+u_{2i})\,A_i,\qquad A_i=m(2,\dots,i)\,m(i,\dots,n,1,2)\big|_{u_{2j}\to v^{(i)}_j}, \tag{$*$}$$
for any values with the $`u_{2j}`$ pairwise distinct and $`u_{2j}\ne\pm i`$. Both conditions hold wherever the two sides are finite: $`\cot z`$ never equals $`\pm i`$, and the shifted cotangents are finite exactly when $`X_{2j}-X_{2i}\notin\mathbb Z/\alpha'`$.

## Proof

**Lemma 1 (factorization, cyclic symmetry).** $`m(p)`$ is a polynomial in the chord variables of degree at most 1 in each, and for every chord $`e=p_ap_b`$,
$$\partial m(p)/\partial u_e = m(p_a,\dots,p_b)\;m(p_b,\dots,p_{m-1},p_0,\dots,p_a).$$
Also $`m(p)`$ is unchanged by rotating $`p`$.
*Proof.* A dissection uses a chord at most once; the dissections that use $`e`$ are pairs of dissections of the two sides. The weights depend only on cell sizes, so rotation changes nothing. ∎

**Lemma 2 (cubic recursion).** For $`m\ge4`$,
$$m(p)=u_{p_1p_{m-1}}m(p_1..p_{m-1})+u_{p_0p_{m-2}}m(p_0..p_{m-2})+\sum_{j=2}^{m-3}\big(u_{p_0p_j}u_{p_jp_{m-1}}+1\big)\,m(p_0..p_j)\,m(p_j..p_{m-1}).$$
This is the Berends–Giele type recursion of arXiv 2602.15102. A short proof from the diagram sum: sort dissections by the cell $`R`$ that contains the edge $`p_0p_{m-1}`$. If $`R`$ is a triangle $`p_0p_jp_{m-1}`$ we get the three $`u`$-terms. If $`|R|=2k+1\ge5`$, with vertices $`p_0=p_{i_0},p_{i_1},\dots,p_{i_{2k}}=p_{m-1}`$, cutting $`R`$ at $`p_{i_r}`$ for even $`r=2,\dots,2k-2`$ gives two odd cells of sizes $`r+1`$ and $`2k-r+1`$. The term $`m(p_0..p_j)m(p_j..p_{m-1})`$ with $`j=i_r`$ counts exactly these, and $`\sum_r C_{r/2-1}C_{k-r/2-1}=C_{k-1}`$ is the Catalan recursion. Cuts at odd $`r`$ give even cells, which have weight 0. ∎

**Lemma 3 (vertex lemma).** Let $`\sigma^2=-1`$. If every chord at $`p_1`$ has $`u=-\sigma`$, then for $`m\ge4`$
$$m(p)=(u_{p_0p_2}-\sigma)\;m(p_0,p_2,p_3,\dots,p_{m-1}).$$
*Proof.* Induction on $`m`$. For $`m=4`$: $`m(p)=u_{p_0p_2}+u_{p_1p_3}=u_{p_0p_2}-\sigma`$. For $`m\ge5`$ use Lemma 2. Rotate $`(p_1,\dots,p_{m-1})`$ to $`(p_{m-1},p_1,\dots,p_{m-2})`$ (Lemma 1); by induction $`m(p_1..p_{m-1})=(u_{p_2p_{m-1}}-\sigma)m(p_2..p_{m-1})`$. Also $`m(p_0..p_j)=(u_{p_0p_2}-\sigma)m(p_0,p_2..p_j)`$ for $`j\ge3`$, and the same for $`j=m-2`$. Collect the terms with $`m(p_2..p_{m-1})`$, from the first term and from $`j=2`$:
$$-\sigma(u_{p_2p_{m-1}}-\sigma)+(u_{p_0p_2}u_{p_2p_{m-1}}+1)=u_{p_2p_{m-1}}(u_{p_0p_2}-\sigma).$$
Now every term carries the factor $`u_{p_0p_2}-\sigma`$, and what remains is Lemma 2 for $`(p_0,p_2,\dots,p_{m-1})`$. ∎

**Lemma 4 (a cotangent partial-fraction identity).** Let $`c_j`$ ($`j\in T`$) be distinct with $`c_j\ne\pm\sigma`$, and $`Q_j=\prod_{k\in T,k\ne j}\frac{c_kc_j+1}{c_j-c_k}`$. Then
$$\prod_{j\in T}c_j=\sigma^{|T|}+\sum_{j\in T}(c_j-\sigma)\,Q_j .$$
*Proof.* $`g(x)=\prod_k(c_kx+1)-\prod_kc_k\prod_k(x-c_k)`$ has degree $`<|T|`$ and $`g(c_j)=(c_j^2+1)\prod_{k\ne j}(c_kc_j+1)`$. By Lagrange interpolation, $`g(x)=\sum_j(c_j^2+1)Q_j\prod_{k\ne j}(x-c_k)`$. Put $`x=-\sigma`$, use $`c_k(-\sigma)+1=-\sigma(c_k+\sigma)`$ and $`c_j^2+1=(c_j-\sigma)(c_j+\sigma)`$, and divide by $`\prod_k(c_k+\sigma)\ne0`$. ∎

By linearity, Lemma 4 extends from monomials to every polynomial $`f`$ of degree at most 1 in each variable $`y_j`$ ($`j\in T`$), with coefficients in other variables:
$$f(c)=f(\sigma,\dots,\sigma)+\sum_{j\in T}(c_j-\sigma)\;\frac{\partial f}{\partial y_j}\Big|_{y_k=v_k^{(j)}},\qquad v^{(j)}_k=\frac{c_kc_j+1}{c_j-c_k}. \tag{L}$$
(For $`f=\prod_{T'}y_j`$ the derivative term is $`Q_j`$ computed over $`T'`$.)

**Proof of $`(*)`$.** Take $`f=m(1,\dots,n)`$, variables $`y_j=u_{2j}`$ for $`T=\{4,\dots,n\}`$, values $`c_j=u_{2j}`$. By Lemma 1 (with a rotation), $`\partial f/\partial u_{2j}=m(2..j)\,m(j..n,1,2)`$, and this does not involve $`u_{2j}`$. Evaluated at $`v^{(j)}`$ it is exactly $`A_j`$. By Lemma 3 with $`-\sigma`$ in place of $`\sigma`$, $`f(\sigma,\dots,\sigma)=(u_{13}+\sigma)\,M`$, where $`M=m(1,3,4,\dots,n)`$. So (L) gives, for both $`\sigma=i`$ and $`\sigma=-i`$,
$$m(1..n)=(u_{13}+\sigma)M+\sum_j(u_{2j}-\sigma)A_j .$$
Subtracting the two cases gives $`2i\,(M-\sum_jA_j)=0`$, so $`M=\sum_jA_j`$ and $`m(1..n)=\sum_j(u_{13}+u_{2j})A_j`$. Finally $`m(1,2,3,j)=u_{13}+u_{2j}`$. ∎

**Remark (the shift picture).** The same argument in angles: shifting every $`\pi\alpha'X_{2j}`$ by a common $`s`$ leaves each $`A_i`$ unchanged and only moves $`u_{2i}`$ in $`m(1,2,3,i)`$. As a function of $`s`$, the left side is $`\pi`$-periodic. It has only simple poles, at $`s=-\pi\alpha'X_{2j}`$ (it is affine in each $`u_{2j}`$, and no other variable depends on $`s`$), and the residues match by Lemma 1. It stays bounded as $`{\rm Im}\,s\to\pm\infty`$, where every $`u_{2j}\to\mp i`$. So left minus right is constant in $`s`$. Lemma 3 gives its limits as $`{\rm Im}\,s\to\pm\infty`$, and these vanish at $`u_{13}=\pm i`$. Since the difference is affine in $`u_{13}`$, it is zero. The algebraic proof above is this argument, with Lagrange interpolation in place of Liouville's theorem.

## Checks

`check.py` evaluates both sides of $`(*)`$ exactly (rational numbers) for $`n=4,\dots,8`$ from Mizera's diagram sum. It also checks Lemma 3 with $`\sigma=i`$ (Gaussian rationals) and rotation invariance. All pass. An earlier floating-point check of the cot-variable form passed for $`n\le 9`$.

## Lean

Complete for Mizera's diagram formula; the identification with the inverse KLT kernel is a published theorem, cited. File: [lean/Main.lean](lean/Main.lean), 1,436 lines, no `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), about 18 s with Lean 4 and Mathlib. The proof starts from Mizera's diagram sum, not from the cubic recursion.

- `mz` is Mizera's rule: the sum over dissections of the polygon into cells with an odd number of vertices, each chord $`ab`$ giving $`u_{ab}`$ and each $`(2p+1)`$-gon cell giving the Catalan number $`C_{p-1}`$. It is written through the cell $`R`$ that contains the closing edge $`f_0f_{m-1}`$. The vertices of $`R`$ form a path $`0=i_0<\dots<i_k=m-1`$; every gap of length at least 2 carries the chord $`f_{i_r}f_{i_{r+1}}`$ and a dissection of the pocket polygon $`f_{i_r},\dots,f_{i_{r+1}}`$; $`R`$ gets weight `wt (k+1)`. Every dissection arises exactly once this way, which is the comment in the file that links the encoding to dissections.
- `mz_eq_mb`: the diagram sum satisfies the cubic recursion of Lemma 2. The proof splits off triangular root cells and uses the Catalan convolution $`C_{p}=\sum_{a} C_a C_{p-1-a}`$ (`wt_conv`) together with path concatenation (`pathG_concat`).
- `check_m4`, `check_m5`: the paper's printed formulas: $`m_4=u_{13}+u_{24}`$ and $`m_5=(u_{13}u_{14}+\text{cyc.})+1`$. `check_m6`: the six-point sum (14 triangulations plus 6 pentagon–triangle dissections). The paper prints no six-point formula.
- Lemma 1 (`mb_pd`), rotation invariance (`mb_rot`), Lemma 3 (`vertex`), the interpolation (L) (`interp`, which contains Lemma 4).
- `main_mz`: the recursion in the variables $`u`$ over $`\mathbb C`$, for Mizera's diagram sum, assuming the $`u_{2j}`$ ($`4\le j\le n`$) are pairwise distinct and $`u_{2j}\neq\pm i`$.
- `main_X`: the same in the variables $`X`$, with $`u_{ab}=\cot(\pi\alpha'X_{ab})`$ and the paper's shift $`X_{2j}\to X_{2j}-X_{2i}`$ ($`j\neq i`$), assuming $`\sin(\pi\alpha'X_{2j})\neq0`$ and $`\sin(\pi\alpha'(X_{2j}-X_{2k}))\neq0`$ for $`4\le j\neq k\le n`$. Then $`\cot\neq\pm i`$ and the $`u_{2j}`$ are distinct automatically, and $`\cot(a-b)=(\cot a\cot b+1)/(\cot b-\cot a)`$ turns the shift into the substitution of $`(*)`$.

Not in Lean: Mizera's identification of the inverse KLT kernel with the diagram sum (cited, see below). This link needs two steps: the inverse of the sine-product kernel $`S_{\alpha'}(\sigma|\rho)`$ only gives entries $`m(1\sigma\,n{-}1\,n\,|\,1\rho\,n\,n{-}1)`$, so $`m(\mathbb 1|\mathbb 1)`$ needs the expansion of the ordering $`12\cdots n`$ in the right basis through the open-string monodromy relations; Mizera then proved that the resulting entries equal the diagram sum using twisted intersection theory (arXiv 1706.08527, Lemma 1). We know of no algebraic proof of that theorem, even in the field-theory limit, where the algebraic proof of Frost, Mafra and Mason is itself a substantial paper.

## What is used from the literature

- That the diagonal inverse KLT kernel $`m_n^{\alpha'}=(\mathcal S_{\alpha'})^{-1}`$ equals Mizera's diagram sum with Catalan vertex weights. This is cited, as in the paper itself, and is the only input not proved in Lean. Mizera proposed the rule in arXiv 1610.04230, Section 2.2, and proved it in arXiv 1706.08527, Lemma 1 (via the Kita–Yoshida self-intersection formula). The paper under study uses this rule. arXiv 2602.15102 introduces the cubic recursion of Lemma 2. Lemma 2 is proved here from the diagram sum, so 2602.15102 is credited but not relied on.

## Earlier work and search

We found no earlier proof. Searched: GitHub issues, READMEs and code (arXiv id, title words, author names, "associahedral grid", "inverse KLT"); indexes of AI-written preprints and results; physics-commons; the blakestone-x/math file tree; OpenAlex title search. Read in full text: the 8 papers citing 2508.20161 and the arXiv papers from 2025 on that cite Mizera's 1610.04230 or 1706.08527 (34), plus 2610.30862 and 2611.06810. arXiv 2602.15102 proves the cubic recursion of Lemma 2, not this one, and names the associahedral grid only as an open direction. Kim–Stalknecht (2603.28543) and Kampf–Novotný–Podivín–Stalknecht (2611.18836) cite the associahedral grid but do not prove the recursion. arXiv v2 (matching the PRL version) still states it as verified to $`n=10`$, and it has no supplementary material.
