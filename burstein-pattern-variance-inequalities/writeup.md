# Burstein's lattice-path inequalities for pattern counts: the two open conjectures

**AI-assisted proof (Claude)**

**Source.** A. Burstein, *Pattern containment and combinatorial inequalities*, arXiv math/0206078 (2002). Section 1, Conjecture 2, and the conjecture stated after Theorem 2 in Section 2.

**In short.** Burstein's Conjecture 2 is true: the smallest leading variance coefficient over all patterns of a given length, divided by the largest, tends to 0. His conjecture for words is also true: inequality (2) is strict whenever the pattern uses at least two letters. His Conjecture 1 (strictness of (1)) was proved by Burstein and Hästö (*Packing sets of patterns*, arXiv math/0409244, 2004; European J. Combin. 31 (2010)), Lemma 4.3, and again by Janson, Nakamura and Zeilberger (2015, Theorem 4.4). We use the same centred-matrix idea as Burstein–Hästö and restate it below because the other two proofs build on it. Everything is also checked in Lean.

## Setting

For $`0\le i,j\le m`$ put $`[i,j]_m=\binom{i+j}{i}\binom{2m-i-j}{m-i}`$, and let $`A_m=([i,j]_m)`$, an $`(m+1)\times(m+1)`$ matrix. Write $`N=m+1`$ and $`r=r_m=\binom{2m+1}{m}`$.

- **Theorem 1 (Burstein).** For every permutation $`\tau`$ of $`\{0,\dots,m\}`$: $`L(m,\tau)=\sum_{i,j}[i,j]_m[\tau i,\tau j]_m\ \ge\ R=r^2`$.
- **Conjecture 1.** The inequality is strict for $`m>0`$.
- **Conjecture 2.** With $`M^*(m)=\max_\tau(L-R)`$ and $`M_*(m)=\min_\tau(L-R)`$: $`\lim_{m\to\infty} M_*(m)/M^*(m)=0`$.
- **Theorem 2 (words).** For $`\tau`$ a map of $`\{0..m\}`$ onto $`\{0..l\}`$: $`\sum_{i,j}[i,j]_m[\tau i,\tau j]_l\ \ge\ \frac{(2m+1)!\,(2l+1)!}{(m!)^2((l+1)!)^2}`$. Burstein: "We conjecture, however, that the strict inequality holds if $`l>0`$."

$`L-R`$ is a positive multiple of the coefficient of $`n^{2m+1}`$ in the variance of the number of copies of $`\tau`$ in a random permutation of length $`n`$.

## Three facts

**(F1) Row sums.** $`\sum_j [i,j]_m=r`$ for every $`i`$. This is Vandermonde's identity: count paths from $`(0,0)`$ to $`(m+1,m)`$ by the step from column $`i`$ to column $`i+1`$.

**(F2) $`A_m`$ is positive definite.** $`\binom{i+j}{i}=\sum_k\binom ik\binom jk`$ is the Gram matrix $`PP^T`$ of the lower unitriangular Pascal matrix $`P`$, so it is positive definite. The same holds for $`\binom{(m-i)+(m-j)}{m-i}`$. $`A_m`$ is their entrywise product, so it is positive definite by the Schur product theorem.

**(F3) The centred matrix.** Let $`B=A_m-\frac rN J`$, where $`J`$ is the all-ones matrix. By (F1), $`B\mathbf 1=0`$. For $`x\perp\mathbf 1`$ we have $`x^TBx=x^TA_mx>0`$. So $`B`$ is positive semidefinite with kernel exactly $`\mathbb R\mathbf 1`$.

For a permutation matrix $`P_\tau`$, expanding $`A=B+\frac rNJ`$ and using $`B\mathbf 1=0`$ gives

```math
L(m,\tau)-r^2=\langle B,\;P_\tau BP_\tau^T\rangle=\operatorname{tr}(B\,P_\tau BP_\tau^T).\qquad(\ast)
```


## Conjecture 1 (known: Burstein–Hästö 2004, Lemma 4.3)

Burstein and Hästö diagonalise $`A_m`$, whose eigenvector for the top eigenvalue is $`\mathbf 1`$, and compare traces. The same argument in our notation:


The right side of $`(\ast)`$ is the trace of a product of two positive semidefinite matrices, so it is $`\ge0`$. It equals 0 only if $`P_\tau BP_\tau^T\,B=0`$, that is, only if the range of $`P_\tau BP_\tau^T`$ lies in $`\ker B=\mathbb R\mathbf 1`$. That range is $`P_\tau(\mathbf 1^\perp)=\mathbf 1^\perp`$, which is not contained in $`\mathbb R\mathbf 1`$ when $`m\ge1`$. So the inequality is strict.

## Conjecture 2: proof

*Maximum.* By Cauchy–Schwarz, $`\langle B,P BP^T\rangle\le\|B\|_F^2`$, with equality at $`\tau=\mathrm{id}`$. So $`M^*(m)=\|B\|_F^2`$, as Burstein notes.

*Average.* Average $`(\ast)`$ over all $`N!`$ permutations. A diagonal entry goes to a uniformly random diagonal entry, and an off-diagonal entry to a uniformly random off-diagonal entry. The entries of $`B`$ sum to 0, so the off-diagonal entries sum to $`-\operatorname{tr}B`$, and

```math
\mathbb E_\tau(L-R)=\frac{(\operatorname{tr}B)^2}{N}+\frac{(\operatorname{tr}B)^2}{N(N-1)}=\frac{(\operatorname{tr}B)^2}{m}.
```

Also $`\operatorname{tr}B=\sum_i\binom{2i}{i}\binom{2m-2i}{m-i}-r=4^m-r<4^m`$.

*Lower bound for the maximum.* We use $`\|B\|_F^2\ge\sum_iB_{ii}^2`$ and the bounds $`\frac{4^k}{2\sqrt k}\le\binom{2k}k\le\frac{4^k}{\sqrt{\pi k}}`$.

- For $`1\le i\le m-1`$ these give $`[i,i]_m\ge 4^m x_i`$, where $`x_i=\frac{1}{4\sqrt{i(m-i)}}\ge\frac1{2m}`$.
- They also give $`r/N\le 4^m y`$, where $`y=1.13\,m^{-3/2}`$.
- For $`m\ge6`$ we have $`x_i>y`$, so $`B_{ii}^2\ge16^m(x_i^2-2x_iy)`$.
- We have $`\sum_{i=1}^{m-1}\frac1{i(m-i)}=\frac2mH_{m-1}\ge\frac{2\ln m}{m}`$.
- The function $`1/\sqrt{x(m-x)}`$ is convex, so $`\sum_i\frac1{\sqrt{i(m-i)}}\le\int_0^m\frac{dx}{\sqrt{x(m-x)}}=\pi`$.

Together these give

```math
\|B\|_F^2\ \ge\ 16^m\Big(\frac{\ln m}{8m}-\frac{1.78}{m^{3/2}}\Big).
```


*Conclusion.* $`M_*(m)`$ is positive (Conjecture 1) and at most the average. Hence

```math
0<\frac{M_*(m)}{M^*(m)}\le\frac{(\operatorname{tr}B)^2}{m\|B\|_F^2}\le\frac{1}{\frac{\ln m}{8}-\frac{1.78}{\sqrt m}}\longrightarrow0.
```

Numerically, the average-to-maximum ratio behaves like $`c/\sqrt m`$: 0.33, 0.25, 0.16, 0.12, 0.085, 0.061 at $`m=10,20,50,100,200,400`$. So the true rate is at least $`O(m^{-1/2})`$.

## The word conjecture: proof

Burstein and Hästö note (Remark 4.8 of math/0409244) that their argument for Lemma 4.3 does not extend to words. It gives only the weaker bound $`\binom{2m-1}{m}\binom{2l-1}{l}`$, which in our indexing is short of (2), so the word conjecture remained open. Their argument needs $`\mathbf 1`$ to be a common eigenvector of $`A_m`$ and of the pulled-back matrix. For a non-injective $`\tau`$ the pulled-back matrix $`SA_lS^T`$ has unequal row sums, so that fails. The proof below splits the gap into a trace term and a separate term $`c^TB'c`$, which measures how unequal the fibre sizes are. It then uses the nonsingularity of $`A_m`$ to rule out equality.


Let $`S`$ be the $`(m+1)\times(l+1)`$ 0-1 matrix of $`\tau`$, so $`S_{i,\tau(i)}=1`$. Let $`B'=A_l-\frac{r_l}{l+1}J`$, and let $`c=S^T\mathbf 1`$ be the vector of fibre sizes. Expand as in $`(\ast)`$, using $`SJ'S^T=J`$, $`\langle B,J\rangle=0`$, and the identity $`\frac{(2m+1)!(2l+1)!}{(m!)^2((l+1)!)^2}=r_mr_l\frac{m+1}{l+1}`$. This gives

```math
\text{LHS}-\text{RHS}=\operatorname{tr}(B\,SB'S^T)+\frac{r_m}{m+1}\,c^TB'c .
```

Both terms are $`\ge0`$, by (F3) for $`B`$ and $`B'`$. Suppose both vanish.

- $`c^TB'c=0`$ forces $`c\in\ker B'=\mathbb R\mathbf 1`$: all fibres have equal size $`k`$.
- Then $`SB'S^T\mathbf 1=kSB'\mathbf 1=0`$. Vanishing of the first term puts the range of $`SB'S^T`$ inside $`\mathbb R\mathbf 1`$, and $`\mathbf 1`$ is in its kernel, so $`SB'S^T=0`$.
- Hence $`B'^{1/2}S^T=0`$, so the range of $`S^T`$ lies in $`\ker B'=\mathbb R\mathbf 1`$. But $`\tau`$ is onto, so $`S^T`$ has rank $`l+1`$.

This is possible only for $`l=0`$. So the inequality is strict for every $`l>0`$.

## Checks

`check.py` uses exact integer arithmetic.

- For $`m\le8`$, all permutations: minimum $`>0`$; maximum at the identity; average $`=(\operatorname{tr}B)^2/m`$.
- The average-to-maximum ratio, for $`m`$ up to 400.
- For $`m\le6`$, every surjection in the word inequality: the difference is $`\ge0`$, and it is 0 only for $`l=0`$.

## Earlier work and searches

- Conjecture 1 is Lemma 4.3 of A. Burstein, P. Hästö, *Packing sets of patterns*, arXiv math/0409244 (2004), European J. Combin. 31 (2010). Its Remark 4.5 notes that the identity gives the maximum and asks which permutations give the minimum. Its Remark 4.8 says the method gives only a weaker bound for words. Neither Conjecture 2 nor the strict word inequality is treated there. Dimitrov–Khare (arXiv 2109.09183, Lemma 6.2) also credit Burstein–Hästö.
- Conjecture 1 is also Theorem 4.4 of S. Janson, B. Nakamura, D. Zeilberger, *On the asymptotic statistics of the number of occurrences of multiple permutation patterns*, J. Comb. 6 (2015), arXiv 1312.3955. They prove it by linear independence of the polynomials $`g_{k,i}`$, not by the Schur product theorem.
- M. Bóna, *The copies of any permutation pattern are asymptotically normal*, arXiv 0712.2792 (2007), Proposition 1, proved the variance lower bound Var ≥ c·n^(2k−1) for every pattern of length k, which gives Conjecture 1 again. Burstein–Hästö (2004) remains the first proof. (An earlier version of this write-up said Bóna proved only the identity case; that was wrong.)
- We found no other treatment of Conjecture 2 or of the word conjecture. The searches covered:
  - OpenAlex (the arXiv record shows 0 citations) and web searches;
  - the papers by Janson–Nakamura–Zeilberger, Bóna 0712.2792, Rastegar 2210.12844 and Stinson 2505.22838, all read for the conjectures;
  - GitHub issues, code and README searches;
  - indexes of AI-written preprints and results;
  - Burstein's later arXiv papers (by title), Burstein–Hästö math/0409244, Even-Zohar 1811.07883, Hamaker–Rhoades 2206.06567, Dimitrov–Khare 2109.09183 and the works citing Burstein–Hästö;
  - DataCite.
- We did not read Burstein's later papers in full. His 1998 thesis predates the conjectures.

## Lean

`lean/BursteinInequalities.lean` (one file, 805 lines) builds with Lean 4.36.0 and Mathlib. It uses only the standard axioms (propext, Classical.choice, Quot.sound).

- `BU.br m i j` is $`[i,j]_m=\binom{i+j}{i}\binom{2m-i-j}{m-i}`$.
- `BU.gap m τ` is $`L(m,\tau)-\binom{2m+1}{m}^2`$ for `τ : Equiv.Perm (Fin (m+1))`.
- `BU.Mmax m` and `BU.Mmin m` are the maximum and minimum of `gap m` over all permutations.

Main theorems:

- `BU.word_conjecture`: for $`0<l`$ and `τ : Fin (m+1) → Fin (l+1)` surjective, $`\frac{(2m+1)!\,(2l+1)!}{(m!)^2((l+1)!)^2}<\sum_{i,j}[i,j]_m[\tau i,\tau j]_l`$.
- `BU.conjecture2`: `Tendsto (fun m => Mmin m / Mmax m) atTop (𝓝 0)`.
- `BU.conjecture1`: `0 < gap m τ` for $`m>0`$ (Burstein–Hästö's lemma, obtained here as the case $`l=m`$ of the word theorem).

What the Lean proof does:

- Nothing is assumed. Vandermonde and the row-sum identity are proved from Mathlib's `invOneSubPow` power series. $`\sum_i\binom{2i}{i}\binom{2m-2i}{m-i}=4^m`$ is proved by the recurrence $`(n+1)S_{n+1}=4(n+1)S_n`$.
- The bounds $`16^k\le4k\binom{2k}{k}^2`$ and $`(2k+1)\binom{2k}{k}^2\le16^k`$ are proved by induction.
- The average over the symmetric group is computed by invariance under right multiplication.
- Instead of the constants 1.13 and 1.78, the Lean proof uses $`B_{ii}\ge[i,i]_m/2`$ for $`m\ge32`$ and $`1\le i\le m-1`$. This gives $`\|B\|_F^2\ge\frac{16^m}{64m}H_{m-1}`$ and the ratio bound $`64/\log m`$ (Mathlib's `log_add_one_le_harmonic`).
- The word theorem uses the explicit sum-of-squares identity above, and the separation property of the Gram vectors $`\binom ik\binom{m-i}{k'}`$ in place of positive definiteness.

## Files

`check.py`, `lean/BursteinInequalities.lean`.
