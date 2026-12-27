# Cigler's determinants of binomial residues: Conjectures 12, 13 and 14

**AI-assisted proof (Claude)**

**Source.** Johann Cigler, *Some observations about determinants which are connected with Catalan numbers and related topics*, arXiv:1902.10468 (v2), final section, Conjectures 12, 13 and 14 (equations (108) to (111)).

Throughout, `a mod p` means the least nonnegative residue, used as an ordinary integer, and determinants are computed over the integers. Cigler writes `C_n^{(k)} = k/(n+k) · binom(2n+k−1, n)` for the coefficients of the k-th power of the Catalan generating function (his (4)); `C_n = C_n^{(1)}`. For an integer x, `μ(x)` is the residue of x mod 3 taken in {−1, 0, 1}.

## Summary

| Statement | Status here |
|---|---|
| Conj. 14, (111): `det(binom(i+j+1, i−j+1) mod 3)_{0≤i,j<n} = μ(C_n)` | **Proved** for all n |
| Conj. 13, (109): `det(binom(i+j+k, i−j+1) mod 2)_{0≤i,j<n} = (−1)^{k−1} (C_n^{(k)} mod 2)` | **False as stated** for some even k (smallest: k = 6, n = 4). **Corrected sign proved** (Theorem 2) |
| Conj. 13, (110): `det(binom(i+j+m, i−j+m) mod 2)_{0≤i,j<n} = det(C_{n+i−j}^{(2j+1)} mod 2)_{0≤i,j<m}` | **Proved** (follows from Conj. 12 by Jacobi's theorem) |
| Conj. 12, (108): the inverse of `((−1)^{i−j} (binom(i+j, i−j) mod 2))_{i,j≥0}` is `(C_{i−j}^{(2j+1)} mod 2)_{i,j≥0}` | **Proved** |

Cigler proved the mod-2 case k = 1 of (109) (his (107)/(11)); everything else above was stated as a conjecture.

**Reading of the statements.** In (108) the sign stands outside the reduction: `(−1)^{i−j}·(binom(i+j,i−j) mod 2)`. (The other reading, reducing the signed number, gives a 0/1 matrix whose inverse is not the stated one; we checked this.) In (109) the sign also stands outside the reduction. If it were read inside, the right side would always be 0 or 1, and that is false too: for k = n = 2 the matrix is `[[0,1],[1,0]]`, with determinant −1. The right side of (110) is printed as `det(C_{n−i+j}^{(2i+1)} mod 2)`. That matrix is the transpose of the one used here, `(C_{n+i−j}^{(2j+1)} mod 2)_{0≤i,j<m}`, so the determinants are equal.

## 1. The counterexample to (109)

Take k = 6, n = 4. The entries `binom(i+j+6, i−j+1) mod 2` are

```
0 1 0 0        (6, 1, ., .)
1 0 1 0        (21, 8, 1, .)
0 0 0 1        (56, 36, 10, 1)
0 0 1 0        (126, 120, 55, 12)
```

This is the permutation matrix of (0 1)(2 3), so its determinant is +1. But `C_4^{(6)} = 429` is odd, and (109) predicts `(−1)^{5} = −1`. Further failures occur, for example at (k, n) = (6, 12), (10, 8), (12, 8), (14, 4). In every failure the absolute value is right and only the sign is wrong.

The correct sign: write `v_2` for the 2-adic valuation. Then

**Theorem 2.** For all k ≥ 1 and n ≥ 1,
`det(binom(i+j+k, i−j+1) mod 2)_{0≤i,j<n} = s(n,k) · (C_n^{(k)} mod 2)`, where `s(n,k) = −1` if k is even and `v_2(n) ≤ v_2(k)`, and `s(n,k) = +1` otherwise.

For odd k this is Cigler's statement. For even k it agrees with Cigler's sign `−1` exactly when `v_2(n) ≤ v_2(k)`.

## 2. Reduction to a linear identity (Hessenberg lemma)

All three determinant statements concern a matrix `R = (r(i,j))_{i,j≥0}` with `r(i,j) = 0` for `j > i+1` and `r(i,i+1) = 1`. (For (111): `binom(2i+2, 0) = 1`; for (109): `binom(2i+1+k, 0) = 1`.) Let `D_n` be the leading n×n principal minor, `D_0 = 1`.

**Lemma 1.** Expanding along the last row of a lower Hessenberg matrix with unit superdiagonal gives `D_n = Σ_{j<n} (−1)^{n−1−j} r(n−1, j) D_j`. Equivalently, the vector `u_j = (−1)^j D_j` satisfies

  `Σ_{j=0}^{i+1} r(i,j) u_j = 0` for every i ≥ 0, with `u_0 = 1`.

Conversely, this system determines `u` uniquely from `u_0 = 1`, because the coefficient of `u_{i+1}` is 1. So **a formula `D_n = F(n)` holds for all n if and only if `u_j = (−1)^j F(j)` (with `F(0) = 1`) satisfies the identity above for every i.**

* Conjecture 14 becomes: `Σ_k (binom(i+k+1, 2k) mod 3) · (−1)^k μ(C_k) = 0` for all i ≥ 0. (Note `binom(i+k+1, i−k+1) = binom(i+k+1, 2k)`.)
* Theorem 2 becomes: `Σ_j (binom(i+j+k, i−j+1) mod 2) · u_j = 0` for all i ≥ 0 and k ≥ 1, where `u_0 = 1` and `u_j = (−1)^j s(j,k) (C_j^{(k)} mod 2)` for j ≥ 1.
* Conjecture 12 is already linear: `Σ_k (−1)^{i−k} (binom(i+k, i−k) mod 2) · (C_{k−j}^{(2j+1)} mod 2) = δ_{ij}` for all i, j ≥ 0.

## 3. Proof of the linear identities: Lucas's theorem plus carries

Each identity says that, for every value of the outer variables (i, or (i,k), or (i,j)), a sum over one variable of a product of residues vanishes. Every factor is "digit-local" in base p (p = 3 or 2):

1. **Lucas's theorem.** For 0 ≤ Y, X: `binom(X, Y) ≡ Π_t binom(X_t, Y_t) (mod p)` over the base-p digits. The residue of a product is the product of the residues in F_p, so the residue (and hence its integer representative in {0,…,p−1}, or μ for p = 3) is a function of a running product in F_p.
2. **Arguments are linear forms.** Each argument (for example `i+k+1`, `2k`, `2j+k−2`, `i−j+1`, `k−j−2`) is an integer linear form in the variables plus a constant. Its digits are produced least-significant first by a carry that stays in a bounded range; a final carry of −1 records that the form is negative (and then the binomial is 0 when the form is the lower argument).
3. **The Catalan residues** are written as a difference of two binomials, `C_n^{(k)} = binom(2n+k−2, n) − binom(2n+k−2, n−2)` for n ≥ 1 (Cigler's (4)), and `C_k = binom(2k,k) − binom(2k,k+1)`. The residue of a difference is a function of the two residues in F_p.
4. **Signs and flags.** `(−1)^k` is the parity of the base-3 digit sum of k (as 3 is odd), or the lowest bit of k for p = 2. The sign `s(j,k)` needs only which of j, k has its lowest 1-bit first, and the parity of k. The tests `j = 0`, `k = j`, `i = j` are digit flags.

So for each identity there is a finite automaton whose states record (carries, running F_p products, flags), reading the outer variables' digits and summing over all digits of the summed variable. For a word w of outer digits, the sum equals `e_init · M_{w_1} ⋯ M_{w_L} · M_0^3 · f`, where M_d is the integer transition matrix for outer digit d (summing over the 2 or 3 choices of the summed digit), and f assigns each final state its value (0 if a carry is out of range). Three padding zeros guarantee that, once the word covers the outer variables, every term that is nonzero in the true sum lies in range and every term the automaton includes beyond the true range has true value 0 (its row index form `i − j + 1` or `i − k` is negative, or a form overflows, both of which give weight 0 in the truth and in f).

The identity therefore holds for **all** values of the outer variables if every vector in the span V of `{e_init · M_w}` (all words w) is orthogonal to `g = M_0^3 f`. V is computed exactly by Gaussian elimination over the rationals, closing under the M_d. This is a finite check:

| Identity | p | states | dim V | all of V orthogonal to g |
|---|---|---|---|---|
| Conj. 14 | 3 | 45 | 33 | yes |
| Theorem 2 (corrected (109)) | 2 | 175 | 141 | yes |
| (109) with Cigler's sign | 2 | 175 | 141 | **no** (consistent with Section 1) |
| Conj. 12 | 2 | 225 | 161 | yes |

As a guard against a vacuous automaton, the same automata with the δ term removed, or with Cigler's sign, reproduce the direct sums exactly, including 30 and 76 nonzero values respectively (`prove_all.py`). The Conj. 14 automaton matches the direct sum for i < 200.

This proves Conjecture 14, Theorem 2 and Conjecture 12. ∎

## 4. Proof of (110) from Conjecture 12

Let `A' = (binom(i+j, i−j) mod 2)_{0≤i,j<N}` with N = m+n; it is lower unitriangular, so det A' = 1. With `S = diag((−1)^i)`, Conjecture 12 says `(S A' S)^{−1} = B := (C_{i−j}^{(2j+1)} mod 2)`, so `A'^{−1} = S B S`.

Jacobi's complementary-minor theorem for a matrix of determinant 1: `det A'[I,J] = (−1)^{ΣI+ΣJ} det A'^{−1}[J^c, I^c]`. Take rows `I = {m,…,m+n−1}` and columns `J = {0,…,n−1}`. Then `A'[I,J] = (binom(i+j+m, i−j+m) mod 2)_{0≤i,j<n}`, the left side of (110). On the right, `J^c = {n,…,n+m−1}` and `I^c = {0,…,m−1}`, and `A'^{−1}[J^c, I^c]` has entries `(−1)^{n+a−b} C_{n+a−b}^{(2b+1)} mod 2`, for 0 ≤ a, b < m. Pulling out the signs gives a factor `(−1)^{ΣJ^c+ΣI^c}`, and the total sign `(−1)^{ΣI+ΣJ+ΣI^c+ΣJ^c} = (−1)^{2·Σ_{t<N} t} = +1`. Hence

  `det(binom(i+j+m, i−j+m) mod 2)_{0≤i,j<n} = det(C_{n+i−j}^{(2j+1)} mod 2)_{0≤i,j<m}`. ∎

## 5. Checks

`output.txt` records:

* `prove_all.py`: the four automaton runs in the table above and the non-vacuity checks.
* `direct_check.py`: direct exact determinants. Conj. 14 for n ≤ 40. The k = 6, n = 4 counterexample. All 26 failures of (109) for k ≤ 40, n ≤ 24. Theorem 2 for k ≤ 40, n ≤ 24. (110) for m ≤ 6, n ≤ 12. Conj. 12 for the 40×40 section.

Lemma 1 was also cross-checked: the recursion reproduces the determinants, and Conjecture 14's identity holds for i ≤ 250 by direct summation.

**What is proved, computed, conjectured.** Conjectures 12 and 14 and equation (110) are proved. Equation (109) is disproved, and Theorem 2 (corrected sign) is proved. The proofs of Section 3 are computer-assisted: they rest on a finite exact linear-algebra computation over an automaton built from Lucas's theorem, in the style of automatic proofs of binomial-residue identities. A Lean proof that does not use the automaton is described at the end.

## Prior work

**Partly claimed earlier.** Z. He, "Integer residue determinants and Catalan inverse columns" ([Zenodo 25120985](https://zenodo.org/records/25120985), 12 December 2026), states a proof of Conjecture 14, the same failure of (109) at k = 6 and n = 4, and a corrected sign. It says that the corrected formula and (110) follow from earlier work of Bacher. Zenodo deleted the record as spam on 18 December. We read the statements in the [paper](https://github.com/eli3360593302-hue/published-preprints/blob/main/papers/p01-integer-residue-catalan-determinants/v1.0/Integer%20residue%20determinants%20and%20Catalan%20inverse%20columns.pdf), not its proofs. It does not mention Conjecture 12. For the mod 2 formulas it cites Theorems 1.3(i) and 10.1(ii) of Bacher, [arXiv:math/0406340](https://arxiv.org/abs/math/0406340), which we have not read. The proofs here were found separately and are checked in Lean.

Other Cigler conjectures, from arXiv:2204.09910, 2308.07642 and MathOverflow 328013, have been treated elsewhere (for example the lean4human and ProveIt repositories). Those are different statements. Cigler's homepage version of the paper (catdet.pdf) could not be read from here, so a later revision might already note some of this.

## Files

* `engine.py`: generic automaton prover (base p, linear forms, Lucas products, flags, exact reachable-span check).
* `prove_all.py`: the three identities plus the as-stated (109) and non-vacuity checks.
* `direct_check.py`: direct determinant computations.
* `output.txt`: output of both scripts.

## Lean check

`Cigler.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound).

* **Checked:** Conjecture 12 for all finite sections of the triangular matrices, both products (`conj12`); Theorem 2, i.e. (109) with the corrected sign, for all k, n ≥ 1 (`thm2`); that (109) as printed fails at k = 6, n = 4 (`conj109_false`); (110) for all m, n (`eq110`); Conjecture 14 for all n (`conj14`).
* **Assumed:** nothing.
* **A shorter proof than Section 3.** The Lean proof does not use the automaton. Each sum is split by the last digit of the summation variable, and Lucas's theorem sends it to sums of the same few shapes for the remaining digits. The relations between them then follow by induction on the number of digits. Some details:
  * For (109) everything reduces to three sums, for example Σ_j (binom(i+j+k, 2j+k) mod 2)(binom(2j+k, j) mod 2), and each of them equals 1 for all i, k ≥ 0.
  * For Conjecture 12 four products of matrices suffice. The simplification behind it is C_{i−j}^{(2j+1)} ≡ binom(2i+1, i−j) mod 2.
  * For Conjecture 14 eight sums suffice, using 2(x mod 3) = 3μ(x)² − μ(x).
