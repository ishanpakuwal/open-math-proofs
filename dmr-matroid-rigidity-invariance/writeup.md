# The d-rigidity matroid of a represented matroid is not a combinatorial invariant

**AI-assisted proof (Claude)**

**Source.** Mike Develin, Jeremy L. Martin and Victor Reiner, *Rigidity theory for matroids*, Comment. Math. Helv. 82 (2007), 197–233; arXiv math/0503050 (2005). Question 8.2 (repeated as Problem 4 of Section 9):

> Is $`R_d(M)`$ a combinatorial invariant of $`M`$, or does it depend on the choice of field $`F`$ and the particular representation $`\{v_1,\dots,v_n\}`$ of $`M`$ in $`F^r`$?

The paper shows that the answer is yes for $`d=2`$ (Nesting Theorem) and that $`R_d(M)`$ is invariant under projective equivalence (Proposition 8.1). It reports (Example 8.3) two inequivalent representations of the $`3\times3`$ grid matroid whose $`R_2`$ and $`R_3`$ agree, and says the general case is open. The published version says the same.

**In short.** The answer is no for every $`d\ge3`$ (complete in Lean). The uniform matroid $`U_{3,6}`$ has two representations over $`\mathbb Q`$ whose $`d`$-rigidity matroids differ for every $`d\ge3`$: six points on a conic, and six points in general position not on a conic.

## Definitions (from the paper)

$`M`$ is represented by $`v_1,\dots,v_n\in F^r`$. Let $`\varphi`$ be a $`d\times r`$ matrix whose entries are independent transcendentals over $`F`$. The $`d`$-rigidity matroid $`R_d(M)`$ is the matroid of the vectors $`v_i\otimes\varphi(v_i)\in F^r\otimes F(\varphi)^d`$ (Definition 2.3).

## The answer

**Lemma.** If $`d\ge r`$, then a set $`S\subseteq[n]`$ is independent in $`R_d(M)`$ if and only if the vectors $`v_i\otimes v_i`$, $`i\in S`$, are linearly independent over $`F`$.

*Proof.* By Proposition 8.4 of the paper, $`R_d(M)=R_r(M)`$ for $`d\ge r`$, so take $`d=r`$. Then $`\varphi`$ is an invertible $`r\times r`$ matrix over $`F(\varphi)`$ (its determinant is a nonzero polynomial in the transcendentals), and $`v_i\otimes\varphi(v_i)=(I\otimes\varphi)(v_i\otimes v_i)`$. An invertible linear map preserves linear independence, so the vectors $`v_i\otimes\varphi(v_i)`$ ($`i\in S`$) are independent over $`F(\varphi)`$ if and only if the $`v_i\otimes v_i`$ are. The $`v_i\otimes v_i`$ have entries in $`F`$, and vectors over $`F`$ are independent over $`F(\varphi)`$ if and only if they are independent over $`F`$. $`\square`$

In other words, $`R_\infty(M)`$ is the matroid of the images of the points $`[v_i]`$ under the quadratic Veronese map: a set $`S`$ is dependent exactly when the points $`[v_i]`$, $`i\in S`$, fail to impose independent conditions on quadrics.

**Theorem.** For every $`d\ge3`$ there is a matroid with two representations over $`\mathbb Q`$ whose $`d`$-rigidity matroids differ. One example is $`U_{3,6}`$, represented by

```math
E_1=\{(1,t,t^2):t=0,1,\dots,5\}\quad\text{and}\quad E_2=\{e_1,e_2,e_3,(1,1,1),(1,2,3),(1,3,7)\}.
```


*Proof.* In both sets every three vectors are linearly independent (no three of the six points of the projective plane are collinear), so both represent $`U_{3,6}`$. Here $`r=3\le d`$, so the Lemma applies. Symmetric $`3\times3`$ matrices form a 6-dimensional space, and $`v\otimes v`$ is the symmetric matrix $`vv^T`$.

- The points of $`E_1`$ lie on the conic $`y^2=xz`$: the symmetric matrix $`Q`$ of the form $`y^2-xz`$ satisfies $`\operatorname{tr}(Q\,vv^T)=v^TQv=0`$ for all six vectors. So the six matrices $`vv^T`$ lie in a hyperplane and are dependent. The whole ground set is dependent in $`R_d(M_1)`$.
- The six matrices $`vv^T`$ for $`E_2`$ are linearly independent (exact rank computation in `check.py`; equivalently, no conic passes through the six points). So the whole ground set is a basis of $`R_d(M_2)`$.

Hence $`R_d(M_1)\ne R_d(M_2)`$ although $`M_1=M_2=U_{3,6}`$. $`\square`$

Taking a direct sum with coloops gives examples of every rank $`r\ge3`$. The example is consistent with Example 8.3 of the paper: for the $`3\times3`$ grid, the paper's $`R_3`$ has as bases all 6-sets except the complements of the eight affine lines, and the complement of a line in the grid is the union of two parallel lines, which is a (degenerate) conic. `check.py` confirms that these eight 6-sets are exactly the dependent ones for $`vv^T`$. Both of the paper's grid representations put the same 6-sets on pairs of lines, which is why their $`R_3`$ agree.

**Remark on novelty.** The matroid of $`\{v_i\otimes v_i\}`$ is the symmetric square of the represented matroid, and it is classical that symmetric and tensor products of matroids are not determined by the matroids alone (Las Vergnas and Mason, around 1981; see the recent work on matroid products cited below). The content here is only the identification of $`R_d(M)`$, $`d\ge r`$, with this symmetric square, which answers the question. The answer is therefore small.

## Checks

`check.py` (exact rational arithmetic) checks that $`E_1`$ and $`E_2`$ represent $`U_{3,6}`$; that the ranks of $`\{vv^T\}`$ are 5 and 6; that the rank of the rigidity matrix with random integer $`\varphi`$ is 5 and 6 for $`d=3,4,5,6`$ (agreeing with the Lemma); and the Example 8.3 count.

## Lean

`lean/DMRRigidityMatroid.lean` (164 lines, Lean 4.36.0 with Mathlib) compiles and uses only the standard axioms. It works directly from Definition 2.3 and does not use Proposition 8.4 or the Lemma above.

- $`F(\varphi)`$ is `FractionRing (MvPolynomial (Fin d × Fin 3) ℚ)`, and $`\varphi`$ is the $`d\times3`$ matrix of the variables. `rigVec d v` is the vector $`v\otimes\varphi(v)`$, indexed by `Fin 3 × Fin d`.
- `DMR.question_8_2` (every $`d\ge3`$): every three of the vectors $`E_1`$ are linearly independent over $`\mathbb Q`$, and likewise for $`E_2`$ (so both represent $`U_{3,6}`$); the six vectors $`v\otimes\varphi(v)`$, $`v\in E_1`$, are linearly dependent over $`F(\varphi)`$; and the six for $`E_2`$ are linearly independent.
- Dependence (`conic_dependent`, any $`d`$): the coefficients $`1,-5,10,-10,5,-1`$ kill every entry, because each entry of $`v_t\otimes\varphi(v_t)`$ is a polynomial of degree at most 4 in $`t`$.
- Independence (`general_independent`): the $`6\times6`$ minor at the coordinates $`(a,i)`$, $`a\le i\le2`$, uses only the top three rows of $`\varphi`$. Its determinant is a polynomial in the entries of $`\varphi`$; evaluating at $`\varphi=(I_3\mid0)^T`$ gives the determinant of the matrix of the $`vv^T`$, which is nonzero because Lean checks an explicit inverse.

## Earlier work and searches

The published version (Comment. Math. Helv. 2007) still lists the question as open (Problem 4). Its 8 OpenAlex citers (reflection frameworks, symmetric frameworks, graph varieties, camera location, rigidity on surfaces, homological methods) do not treat it; the text of each one with an arXiv copy was searched. Recent papers on symmetric tensor matroids and matroid products (arXiv 2405.00778, 2503.14780, 2609.16747) do not cite Develin–Martin–Reiner, as far as checked. The searches also covered:

- web searches for the question and the paper;
- GitHub issue, README and code searches (arXiv id, title, author names, topic words);
- indexes of AI-written preprints and results;
- DataCite ("rigidity matroid" with representation or conic; the three authors).

None answers the question.

## Files

`check.py`, `lean/DMRRigidityMatroid.lean`.
