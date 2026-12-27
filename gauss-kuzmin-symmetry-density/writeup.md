# Almost no strings have a nontrivial Gauss–Kuzmin symmetry

**AI-assisted proof (Claude)**

## Source

Shreyas Singh, Zhuo Zhang and A. J. Hildebrand, *An Elementary Characterization of the Gauss–Kuzmin Measure in the Theory of Continued Fractions*, INTEGERS 25 (2025), arXiv:2511.01992.

### Definitions from the paper

- For a string $`a=(a_1,\dots,a_n)`$ of positive integers, $`P_{GK}(a)`$ is the Gauss–Kuzmin measure of the set of $`x\in(0,1)`$ whose continued fraction starts with $`a_1,\dots,a_n`$.
- A **nontrivial symmetry** of $`a`$ is a permutation $`\sigma`$ such that $`\sigma(a)\ne a`$, $`\sigma(a)\ne\overleftarrow a`$ (the reversal of $`a`$), and $`P_{GK}(\sigma(a))=P_{GK}(a)`$.
- $`f(N,n)`$ counts the tuples $`a_1<\dots<a_n\le N`$ that have some permutation with a nontrivial symmetry, and $`\delta(N,n)=f(N,n)/\binom Nn`$.

### The conjectures

- **Conjecture 4:** for $`n\ge4`$, $`\;N^{-n}\,\#\{a\in\{1,\dots,N\}^n: a \text{ has a nontrivial symmetry}\}\to0`$.
- **Conjecture 5(i):** $`\delta(N,4)\to0`$.
- **Conjecture 6:** $`\delta(N,n)\to0`$ for every $`n\ge4`$.

The paper also proposes **Conjecture 5(ii):** $`\log f(N,4)/\log N\to1`$. It supports Conjectures 4–6 with computations up to $`N=120`$ for $`n=4`$, $`N=60`$ for $`n=5`$ and $`N=35`$ for $`n=6`$.

## Result

**Theorem.** Let $`n\ge3`$. For every $`N`$, the number of strings $`a\in\{1,\dots,N\}^n`$ that have a nontrivial symmetry is at most $`(n!/2-1)\cdot 2n\cdot N^{n-1}`$. Consequently:

- $`f(N,n)\le n!\cdot n\cdot N^{n-1}`$;
- $`\delta(N,n)=O_n(1/N)`$.

This proves Conjectures 4, 5(i) and 6. Conjecture 5(ii), which asks for the growth exponent $`1`$ of $`f(N,4)`$, is **not** proved here. See the end of this write-up.

## Proof

### Step 1: reduce to a polynomial identity

Let $`K(x_1,\dots,x_m)`$ be the continuant, with $`K()=1`$, $`K(x_1)=x_1`$ and $`K(x_1,\dots,x_m)=x_1K(x_2,\dots,x_m)+K(x_3,\dots,x_m)`$.

The convergent matrix of $`a`$ is
```math
C(a)=\begin{pmatrix}p'&p\\ q'&q\end{pmatrix},\qquad q=K(a_1..a_n),\;\; p=K(a_2..a_n),\;\; q'=K(a_1..a_{n-1}).
```
The paper's Lemma 2.5 and Lemma 5.2 give $`P_{GK}(a)=\log_2\!\big(1+(-1)^n/\chi(a)\big)`$ with $`\chi(a)=(p+q)(q'+q)`$. So for two strings of the same length,
```math
P_{GK}(a)=P_{GK}(b)\iff\chi(a)=\chi(b).
```

A continuant is linear in its first entry and in its last entry. Hence
```math
p+q=K(a_1+1,a_2,\dots,a_n),\qquad q'+q=K(a_1,\dots,a_{n-1},a_n+1),
```
so
```math
\chi(a)=K(a_1+1,a_2,\dots,a_n)\,K(a_1,\dots,a_{n-1},a_n+1).
```
This is a polynomial in $`a`$ with integer coefficients and total degree $`2n`$.

`check.py` confirms this formula against the Gauss measure of the cylinder computed directly from its endpoints, on 200 random strings.

### Step 2: the key lemma

**Lemma.** If $`n\ge3`$ and $`\sigma\notin\{\mathrm{id},\mathrm{rev}\}`$, then $`\chi(a_{\sigma(1)},\dots,a_{\sigma(n)})-\chi(a)`$ is not the zero polynomial.

*Proof.* Write $`\Pi=a_1\cdots a_n`$. A continuant expands as a sum over sets of disjoint adjacent pairs that are deleted, so:

- the degree $`n`$ part of $`K(a)`$ is $`\Pi`$;
- its degree $`(n-1)`$ part is zero;
- its degree $`(n-2)`$ part is $`\sum_{i=1}^{n-1}\Pi/(a_ia_{i+1})`$.

Also $`K(a_1+1,\dots)=K(a)+K(a_2,\dots,a_n)`$, and the top-degree part of $`K(a_2,\dots,a_n)`$ is $`\Pi/a_1`$. Similarly for the last entry. So the homogeneous parts of $`\chi(a)`$ of degree $`2n`$ and $`2n-2`$ are
```math
\Pi^2\qquad\text{and}\qquad \Pi^2\Big(2\sum_{i=1}^{n-1}\frac1{a_ia_{i+1}}+\frac1{a_1a_n}\Big).
```

Each term $`\Pi^2/(a_ja_k)`$ is a monomial. In the degree $`(2n-2)`$ part of $`\chi(a)`$, the coefficient of $`\Pi^2/(a_ja_k)`$ is:

- $`2`$ if $`|j-k|=1`$;
- $`1`$ if $`\{j,k\}=\{1,n\}`$, a pair that is not adjacent because $`n\ge3`$;
- $`0`$ otherwise.

For $`\chi(\sigma a)`$, the coefficient is $`2\cdot[\,j,k\text{ adjacent in the sequence }\sigma(1),\dots,\sigma(n)\,]+[\{j,k\}=\{\sigma(1),\sigma(n)\}]`$.

Suppose the two polynomials were equal. Comparing which coefficients are odd gives $`\{\sigma(1),\sigma(n)\}=\{1,n\}`$. Comparing the even parts then shows that the edges $`\{\sigma(i),\sigma(i+1)\}`$ are exactly the edges $`\{i,i+1\}`$ of the path $`1-2-\dots-n`$. A Hamiltonian path that uses only the edges of a path graph is that path, traversed from one end or the other. So $`\sigma=\mathrm{id}`$ or $`\sigma=\mathrm{rev}`$. $`\square`$

(`check.py` also exhibits, for every $`n\le8`$, a single test point where $`\chi(\sigma a)\ne\chi(a)`$ for all $`\sigma\notin\{\mathrm{id},\mathrm{rev}\}`$.)

### Step 3: count the zeros

For $`\sigma\notin\{\mathrm{id},\mathrm{rev}\}`$, let $`F_\sigma(a)=\chi(\sigma a)-\chi(a)`$. This is a nonzero polynomial of total degree at most $`2n`$. Since $`\chi`$ is invariant under reversal, $`F_{\mathrm{rev}\circ\sigma}=F_\sigma`$, so there are $`n!/2-1`$ distinct polynomials $`F_\sigma`$.

If $`a`$ has a nontrivial symmetry $`\sigma`$, then $`\sigma\ne\mathrm{id},\mathrm{rev}`$ (because $`\sigma(a)\ne a,\overleftarrow a`$) and $`F_\sigma(a)=0`$. By the Schwartz–Zippel lemma (DeMillo–Lipton–Schwartz–Zippel), $`F_\sigma`$ has at most $`2n\,N^{n-1}`$ zeros in $`\{1,\dots,N\}^n`$. Summing over the $`n!/2-1`$ polynomials gives the first claim.

For $`f(N,n)`$: each counted tuple has a permutation that lies in the set just bounded. Each string in that set is a permutation of exactly one sorted tuple. Hence
```math
f(N,n)\le(n!/2-1)\,2n\,N^{n-1}.
```
Since $`\binom Nn\ge (N-n)^n/n!`$, this gives $`\delta(N,n)\le C_n/N`$ for $`N\ge2n`$. $`\blacksquare`$

## Checks

`check.py` (output in `check_output.txt`) does the following:

- It confirms the $`\chi`$ formula against direct cylinder measures.
- It recomputes the paper's counts by brute force: $`f(10,4)=10`$, $`f(20,4)=30`$, $`f(30,4)=47`$, $`f(10,5)=8`$, $`f(20,5)=43`$ and $`f(10,6)=23`$. All match Tables 4–6.
- It checks that $`F_\sigma\not\equiv0`$ for every $`\sigma\notin\{\mathrm{id},\mathrm{rev}\}`$ and $`n\le8`$, as described in Step 2.

Lean: see "Lean check" at the end.

## What stays open

- **Conjecture 5(ii).** This needs $`f(N,4)=N^{1+o(1)}`$. Sympy factors the eleven polynomials $`F_\sigma`$ for $`n=4`$:
  - Five have a linear factor $`a_i-a_j`$, which only removes strings with repeated entries. Their other factor has degree up to 6.
  - The other six are irreducible of degree up to 7.
  
  So the question becomes counting integer points of height $`\le N`$ on these threefolds. Their known one-parameter families give about $`1.8N`$ points, but a uniform $`N^{1+o(1)}`$ bound would require ruling out all other solutions. That needs genuinely Diophantine input, and the argument above does not provide it.
- The growth exponents $`\alpha_n`$ in the paper's (6.2) are likewise untouched. The argument gives only $`\alpha_n\le n-1`$.

## Earlier claims checked (2026-12-26 and 27)

**Claimed earlier.** [mohammedalmuqaimi/Gauss-Kuzmin-formal-proof](https://github.com/mohammedalmuqaimi/Gauss-Kuzmin-formal-proof) (23 December 2026) states proofs of the same three conjectures, 4, 5(i) and 6, with an explicit bound of the same order, (n! − 2)(2n − 1)N^(n−1) exceptional strings for each fixed n ≥ 4. It includes a Lean file that starts from the paper's explicit formula. Like this one, it leaves Conjecture 5(ii) open. We read its README and the statements in its Lean file, not the proof, and did not compile it. The proof here was found separately and is checked in Lean.

- google-deepmind/formal-papers-2025 (`arxiv/2511.01992`) formalises the paper and states Conjectures 4–6 only as `Prop`s, with the lower bounds proved. It does not prove them.
- lefttosolve2/open-math-agents and oneski/left-to-solve-dossiers cover only the paper's Theorem 1.
- GitHub code search found nothing in sparklesviii23/solved-conjectures, 1337isnot1337/solved-conjectures, aadrianvv/kiwi-math-slopdrop, mxym/math or vexpaer/justsomepaper.
- Zenodo has only the paper itself (record 17144494).
- The paper does not appear in the 10m-u open-problems catalog.

## Lean check

File: [GaussKuzmin.lean](GaussKuzmin.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean GaussKuzmin.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** `card_Sym_le` (the counting bound, with a slightly weaker constant than above, still giving O(1/N)), `conjecture_4` (which includes 5(i)) and `conjecture_6`.
- **Assumed:** Nothing beyond Mathlib.
- **By hand only:** the sharper constant. Conjecture 5(ii) is open.
