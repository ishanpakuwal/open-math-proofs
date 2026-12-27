# Which folded path matrices are Singer cycles? (Farrokhi, Conjectures 4.1 and 4.2)

**AI-assisted proof (Claude)**

## The question

M. Farrokhi D. G., *Lattice paths inside a table: Rows and columns linear combinations*, arXiv:1910.09844 (2019), Section 4 ("Singer cycles").

For k ≥ 1, let E_k and O_k be the k × k tridiagonal integer matrices whose diagonal, superdiagonal and subdiagonal entries are all 1, except:

* E_k has bottom-right entry 2 (E_1 = [2]);
* O_k has entry 2 in position (k, k−1) (O_1 = [1]).

These are the transfer matrices of the 2k × ∞ and (2k−1) × ∞ tables, folded along their middle row. An element of GL_k(q) of order q^k − 1 generates a *Singer cycle*. The paper computed the cases n ≤ 500 for q = 2, 3, then conjectured:

* **Conjecture 4.1.** E_n ∈ GL_n(q) has order q^n − 1 only if q = 2 or 3.
* **Conjecture 4.2.** O_n ∈ GL_n(q) is invertible of order q^n − 1 if and only if q = 3 and n is a power of two.

## Results

Let q be any prime power and n ≥ 2.

**Theorem 1 (Conjecture 4.1).** If E_n has order q^n − 1 in GL_n(q), then q ∈ {2, 3}. Moreover, 2n + 1 must be prime.

**Theorem 2 (the "only if" half of Conjecture 4.2).** If O_n has order q^n − 1 in GL_n(q), then q = 3 and n is a power of 2.

**Computed (the "if" half of Conjecture 4.2, not proved in general).** O_n has order 3^n − 1 in GL_n(3) for n = 2, 4, 8, …, 128.

**Remark (n = 1).** Both statements need n ≥ 2. E_1 = [2] has order q − 1 whenever 2 generates F_q^\*, for example q = 5, 11, 13. O_1 = [1] has order q − 1 only for q = 2, and order 1 ≠ 3 − 1 for q = 3. The paper's tables start at n = 2, so presumably n ≥ 2 was intended.

## Proofs

**Lemma A (Singer elements).** Suppose A ∈ GL_k(q), k ≥ 2, has order q^k − 1. Then the characteristic polynomial of A is irreducible over F_q, and det A generates F_q^\*.

*Proof.* Write A = A_s A_u (Jordan decomposition), where A_u is unipotent with order a power of p = char F_q. Since p ∤ q^k − 1, we get A_u = I, so A is semisimple. Its minimal polynomial is then a product of distinct irreducibles of degrees d_1, …, d_r with Σ d_i ≤ k. Each eigenvalue has order dividing q^{d_i} − 1, so ord(A) divides lcm_i (q^{d_i} − 1). If r ≥ 2, this lcm is at most ∏(q^{d_i} − 1) < q^{Σd_i} − 1 ≤ q^k − 1. So r = 1 and d_1 = k, and the characteristic polynomial equals this irreducible minimal polynomial. Let λ ∈ F_{q^k} be an eigenvalue. It has the same order as A, so it generates F_{q^k}^\*. Hence det A = N_{F_{q^k}/F_q}(λ) = λ^{(q^k−1)/(q−1)} has order q − 1. ∎

**Lemma B (eigenvalues).** Over C:

* E_k has the k distinct eigenvalues 1 + 2cos(πj/(2k+1)), j = 1, 3, …, 2k−1;
* O_k has the k distinct eigenvalues 1 + 2cos(πj/(2k)), j = 1, 3, …, 2k−1.

*Proof.* Let T_m = I + A(P_m), the all-ones tridiagonal m × m matrix. Restricted to vectors that are symmetric about the middle (v_i = v_{m+1−i}), T_m acts on the first ⌈m/2⌉ coordinates as E_k for m = 2k, and as O_k for m = 2k − 1. In the middle row, v_{k+1} = v_k when m = 2k, and v_{k+1} = v_{k−1} when m = 2k − 1. The eigenvectors (sin(πji/(m+1)))_i of T_m have eigenvalues 1 + 2cos(πj/(m+1)), and they are symmetric exactly for odd j. ∎

**Lemma C (reducibility over Q).**

* If 2k + 1 is composite, the characteristic polynomial χ(E_k) is reducible over Q.
* If k is not a power of 2, χ(O_k) is reducible over Q.

*Proof.* Let p be an odd prime with p | 2k + 1 and p < 2k + 1. Then j = p is odd and j ≤ 2k − 1. Put m = (2k+1)/p. The eigenvalue 1 + 2cos(πp/(2k+1)) = 1 + 2cos(π/m) = 1 + ζ + ζ⁻¹, where ζ = e^{iπ/m} is a primitive 2m-th root of unity. So it has degree φ(2m)/2 = φ(m)/2 < k over Q.

For O_k, let p be an odd prime dividing k and take j = p. Then 1 + 2cos(πp/(2k)) = 1 + ζ + ζ⁻¹, where ζ is a primitive (4k/p)-th root of unity, of degree φ(4k/p)/2 < 2k/p < k.

In both cases a root of the monic integer polynomial χ has degree less than k, so χ has a proper factor in Z[x]. ∎

**Lemma D (determinants).** Let a_0 = a_1 = 1 and a_j = a_{j−1} − a_{j−2}. Then a_j is the j-th leading principal minor of T_m, and the sequence is periodic: 1, 1, 0, −1, −1, 0, …. Expanding along the last row gives

  det E_k = 2a_{k−1} − a_{k−2},  det O_k = a_{k−1} − 2a_{k−2}  (k ≥ 2).

Reading off the period 6: |det E_k| = 2 if k ≡ 1 (mod 3), and |det E_k| = 1 otherwise; |det O_k| = 2 if k ≡ 0 (mod 3), and |det O_k| = 1 otherwise. ∎

**Proof of Theorem 1.** Let E_n have order q^n − 1 with n ≥ 2. By Lemma A, χ(E_n) is irreducible mod p, hence irreducible over Q (a factorization over Z would reduce mod p). By Lemma C, 2n + 1 is prime. Since 2n + 1 ≥ 5, 3 ∤ 2n + 1, so n ≢ 1 (mod 3) and det E_n = ±1 by Lemma D. By Lemma A, ±1 generates F_q^\*, so q − 1 ≤ 2. ∎

**Proof of Theorem 2.** Let O_n have order q^n − 1 with n ≥ 2. As above, χ(O_n) is irreducible over Q, so n is a power of 2 by Lemma C. Then n ≢ 0 (mod 3), so det O_n = ±1 and q ∈ {2, 3}. Finally, q ≠ 2: modulo 2 the last row of O_n is (0, …, 0, 1). So e_n is a left eigenvector with eigenvalue 1 ∈ F_2, which is impossible by Lemma A. ∎

**On the remaining "if" direction.** For n = 2^a, χ(O_n) is the minimal polynomial of 1 + ζ + ζ⁻¹, where ζ is a primitive 4n-th root of unity. In characteristic 3, ζ² + ζ + 1 = (ζ − 1)², so the eigenvalue is λ = (ζ − 1)²/ζ ∈ F_{3^n}. The conjecture asks that this element be primitive for all a. That is a primitive-element statement of Artin type, and we do not prove it. Its 2-part is fine, because v_2(3^{2^a} − 1) = a + 2 and ζ⁻¹ has order 2^{a+2}. The odd part is the open issue. We checked it for a ≤ 7.

## Checks (`check.py`, output in `check_output.txt`, about 1 minute)

* The determinant formulas and the period-6 values, for 2 ≤ k ≤ 60.
* Irreducibility over Q of χ(E_k) (exactly when 2k + 1 is prime) and of χ(O_k) (exactly when k is a power of 2), for 2 ≤ k ≤ 40.
* For q ∈ {2, 3, 5, 7, 11, 13} and 2 ≤ k ≤ 40: which E_k and O_k have order q^k − 1, by primitivity of the characteristic polynomial mod q. The q = 2, 3 lists for E_k agree with the paper's table. There are none for q ≥ 5, and none for O_k with q = 2.
* O_k over F_3 for k = 2, 4, …, 128 has order 3^k − 1.

## Earlier claims

**Claimed earlier.** Z. He, "Singer orders of two lattice-path transfer matrices" ([Zenodo 24806670](https://zenodo.org/records/24806670), 4 December 2026), states the same two results for n ≥ 2: that Conjecture 4.1 holds, and the same direction of Conjecture 4.2. It reports checking the other direction up to n = 1024, further than here. Zenodo deleted the record as spam on 18 December. We read the [paper](https://github.com/eli3360593302-hue/published-preprints/blob/main/papers/s6-b2-rp-27703/v1.0/Singer%20orders%20of%20two%20lattice-path%20transfer%20matrices.pdf) but did not check its proofs. The proofs here were found separately and are checked in Lean.

The author's later published paper in this series (Yaqubi–Farrokhi–Ghasemian Zoeram, *Lattice paths inside a table I*, Math. Commun. 28 (2023)) does not contain these conjectures.

## Lean check

`SingerCycles.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound).

* **Checked:** Theorem 1 (`theorem1`) and Theorem 2 (`theorem2`) in full, for every finite field and every n ≥ 2, including that 2n + 1 is prime in Theorem 1. The Lean proof of the reducibility step is a little different from the text: instead of eigenvalues over C, it shows that an element of order q^n − 1 has no proper invariant subspace, and that the folding of the path gives one when 2n + 1 is composite (for E_n) or n has an odd prime factor (for O_n).
* **Assumed:** nothing.
* **By script:** the computed "if" half of Conjecture 4.2 (O_n over F_3 for n = 2, 4, …, 128) and the tables in the checks. The general "if" half is still open.
