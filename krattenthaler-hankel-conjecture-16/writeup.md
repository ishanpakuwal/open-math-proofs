# Corrected evaluations of two Hankel determinants of Krattenthaler (arXiv:2103.03969, Conjecture 16)

**AI-assisted proof (Claude)**

## The question

C. Krattenthaler, *A determinant identity for moments of orthogonal polynomials that implies Uvarov's formula for the orthogonal polynomials of rationally related densities*, arXiv:2103.03969 (2021), page 19. While testing his identities (7.12) and (7.15), he mistyped the power of 2 and found two further evaluations, which he stated as Conjecture 16. In both, Y is a variable and c_m = binom(2⌈m/2⌉, ⌈m/2⌉), so c_0, c_1, c_2, … = 1, 2, 2, 6, 6, 20, 20, …. The formulas as printed (checked against a rendered image of page 19) are:

* (7.17)  D_n := det_{0≤i,j≤n−1} ( Y + 2^{−i−j} c_{i+j} ) = −2^{−(n−1)²} ( Y(n−3) + 1 ).
* (7.18)  E_n := det_{0≤i,j≤n−1} ( Y + 2^{−i−j−1} c_{i+j+1} ) = (−1)^{⌊n/6⌋} 2^{−n(n−1)} ( ½⌊(4n+2)/3⌋ Y + 1 ) for even n, and the same with ⌊(4n+4)/3⌋ for odd n.

**Both printed formulas are false.**

* (7.17) already fails at n = 1: the determinant is Y + 1, while the formula gives 2Y − 1. It also fails at n = 2, where the determinant is −(Y + 1)/2. Among n ≤ 24 it holds only for n = 8 and n = 10, by coincidence.
* (7.18) has the right sign and the right slope, but it misses a factor 2 when n ≡ 2 or 3 (mod 6). It holds for n = 1 and first fails at n = 2: the determinant is (3Y + 2)/4, and the formula gives (3Y + 2)/8. It holds exactly for n ≡ 0, 1, 4, 5 (mod 6).

Below we prove the correct evaluations for all n. The journal version of the paper (possibly Ramanujan J., 2021) could not be read from here. It may contain corrected formulas.

## Result

**Theorem (corrected evaluations).** Let T_n be the Chebyshev polynomials of the first kind, and put t_n = T_n(−1/2) = cos(2πn/3). This is 1 if 3 | n and −1/2 otherwise. For all n ≥ 1:

  D_n = 2(−1)^n t_n · 2^{−(n−1)²} · ( ⌊(2n+1)/3⌋ Y + 1 ),

  E_n = 2 W_n · 2^{−n(n−1)} · ( κ_n Y + 1 ),

where W_n = T_n(−1/2)T_{n+1}(0) − T_{n+1}(−1/2)T_n(0), and κ_n = ⌊(4n+2)/3⌋/2 for even n and κ_n = ⌊(4n+4)/3⌋/2 for odd n.

W_n has period 12, with values 1/2, 1, 1, 1/2, 1/2, −1/2, −1/2, −1, −1, −1/2, −1/2, 1/2 for n = 1, …, 12. So its sign is (−1)^{⌊n/6⌋}.

Explicitly:

* D_n = (−1)^{⌊(n+1)/3⌋} 2^{−(n−1)² + [3|n]} (⌊(2n+1)/3⌋ Y + 1).
* E_n = (−1)^{⌊n/6⌋} 2^{−n(n−1) + [n ≡ 2,3 mod 6]} (κ_n Y + 1).

Small cases: D_2 = −(Y+1)/2, D_3 = −(2Y+1)/8, D_4 = −(3Y+1)/512; E_2 = (3Y+2)/4, E_3 = (5Y+2)/64, E_4 = (3Y+1)/4096.

## Proof

**1. Moments.** Let μ be the arcsine measure dx/(π√(1−x²)) on [−1, 1], with total mass 1. Its moments are ∫x^{2k} dμ = b_k := 4^{−k} binom(2k, k), and its odd moments vanish.

* For (7.17): a_m := 2^{−m}c_m. This equals b_k when m = 2k and 2b_k when m = 2k − 1. These are exactly the moments of ν_0 := (1 + 2x) μ = 2(x + 1/2) μ, because ∫x^{2k−1}(1+2x) dμ = 2b_k and ∫x^{2k}(1+2x) dμ = b_k.
* For (7.18): a'\_m := 2^{−m−1}c\_{m+1}. This is 2b\_{k+1} for m = 2k and b\_k for m = 2k − 1. These are the moments of ν\_1 := x(2x + 1) μ = 2x(x + 1/2) μ.

The constant Y is the m-th moment of Y·δ_1 (a point mass at x = 1). So D_n and E_n are the Hankel determinants of ν_0 + Yδ_1 and ν_1 + Yδ_1.

**2. Rank-one update.** For a Hankel moment matrix A of a (signed) measure ν, and v = (1, 1, …, 1)ᵀ = (x^i at x = 1), the matrix determinant lemma gives

  det(A + Y v vᵀ) = det A · (1 + Y · vᵀA^{−1}v) = H_n(ν) (1 + Y K_{n−1}(1, 1)),

where K_{n−1}(x, y) = Σ_{k<n} P_k(x)P_k(y)/h_k is the Christoffel–Darboux kernel of the monic orthogonal polynomials P_k of ν, with h_k = ∫P_k² dν. This holds whenever these polynomials exist, that is, when all Hankel determinants H_k(ν) are nonzero. That is shown below.

**3. Christoffel transforms.** The monic orthogonal polynomials of μ are p_0 = 1 and p_k = 2^{1−k}T_k for k ≥ 1, with h_k = 2^{1−2k} for k ≥ 1 and h_0 = 1. So H_n(μ) = Π h_k = 2^{−(n−1)²}.

For a point z with p_k(z) ≠ 0 for all k, Christoffel's theorem says the monic orthogonal polynomials of (x − z)μ are

  q_k(x) = (p_{k+1}(x) − r_k p_k(x))/(x − z), where r_k = p_{k+1}(z)/p_k(z).

Their norms are ∫q_k²(x − z) dμ = ∫q_k(p_{k+1} − r_k p_k) dμ = −r_k h_k. Products telescope, so H_n((x−z)μ) = Π_{k<n}(−r_k h_k) = (−1)^n p_n(z) H_n(μ).

* For z = −1/2: p_k(−1/2) = 2^{1−k}t_k ≠ 0.
* For the second step (multiplying by x, z = 0): we need q_k(0) ≠ 0. If k is odd, p_k(0) = 0 ≠ p_{k+1}(0). If k is even, p_{k+1}(0) = 0 ≠ p_k(0) and r_k ≠ 0. In both cases q_k(0) ≠ 0.

So all the Hankel determinants involved are nonzero, and step 2 applies.

**4. The constant terms.**

* H_n(ν_0) = 2^n (−1)^n p_n(−1/2) H_n(μ) = 2(−1)^n t_n 2^{−(n−1)²}.
* For ν_1, apply the transform twice: first z_1 = −1/2, giving q_k, then z_2 = 0 to (x + 1/2)μ, giving s_k = (q_{k+1} − ρ_k q_k)/x with ρ_k = q_{k+1}(0)/q_k(0). This gives H_n(ν_1) = 2^n p_n(−1/2) q_n(0) H_n(μ). Substituting q_n(0) = 2(p_{n+1}(0) − r_n p_n(0)) and p_k = 2^{1−k}T_k gives 2^{1−n(n−1)} W_n.

**5. The kernel at (1, 1), (7.17).** For k ≥ 1, put σ_k = t_{k+1}/t_k ∈ {−1/2, 1, −2} (for k ≡ 0, 1, 2 mod 3).

* Then q_k(1) = (2/3)2^{−k}(1 − σ_k).
* Since r_k = σ_k/2 and h_k = 2^{1−2k}, the ν_0-norm of q_k is 2(−r_k h_k) = −2σ_k 4^{−k}. So the k-th kernel term is q_k(1)²/(−2σ_k 4^{−k}) = (2/9)(1 − σ_k)²/(−σ_k). This is 1, 0, 1 for k ≡ 0, 1, 2 (mod 3).
* For k = 0, the term is 1/∫dν_0 = 1.

So K_{n−1}(1, 1) = #{0 ≤ k ≤ n−1 : k ≢ 1 (mod 3)} = ⌊(2n+1)/3⌋. This proves the corrected (7.17).

**6. The kernel at (1, 1), (7.18).** For k ≥ 1, write p_k = 2^{1−k}T_k. Then:

* q_k = 2^{−k}Q_k, with Q_k = (T_{k+1} − σ_k T_k)/(x + 1/2).
* The ν_1-norm of s_k is (Q_{k+1}(0)/Q_k(0))·σ_k·4^{−k}.
* s_k(1) = 2^{−k−1}[Q_{k+1}(1) − (Q_{k+1}(0)/Q_k(0))Q_k(1)].

All powers of 2 cancel. So the k-th kernel term

  (1/4)[Q_{k+1}(1) − (Q_{k+1}(0)/Q_k(0))Q_k(1)]² · Q_k(0)/(Q_{k+1}(0)σ_k)

is a fixed rational function of T_j(1) = 1, T_j(0) and T_j(−1/2) for j = k, k+1, k+2. These values have periods 4 and 3 in j, so the term has period 12 in k (k ≥ 1).

Evaluating one period (exact arithmetic, `check.py`) gives the values 1, 1/2, 1, 1/2, 1, 0 for k ≡ 0, …, 5 (mod 6), including k = 0, whose term 1/∫dν_1 = 1 is computed separately. Summing over k < n gives κ_n, as one checks residue by residue mod 6. This proves the corrected (7.18). ∎

## Checks (`check.py`, output in `check_output.txt`)

* Direct exact determinants (rational Gaussian elimination) agree with both closed forms for all n ≤ 24, at Y = 0, 1 and −3/7. Both sides are linear in Y, so two values already determine them.
* Symbolic determinants in Y for n ≤ 12 also agree.
* The printed formulas, tested for n ≤ 24: (7.17) holds only at n = 8 and 10; (7.18) holds exactly for n ≢ 2, 3 (mod 6).
* The kernel terms are periodic (mod 3 and mod 6) for k ≤ 60, and their partial sums match the floor formulas.

## Earlier claims

No proof or correction of these formulas was found. Searches covered: web searches; GitHub code search (arXiv number, title words, the "mistyped" remark; the hits were only an arXiv listing and unrelated Hankel projects); Zenodo; the 10m-u catalog; and the kolinhuang0427/open-math-results list. The arXiv entry has only v1. A journal version (possibly Ramanujan J., 2021) could not be opened from here, so we have not seen whether the conjecture was changed or settled there. The method is Krattenthaler's own setting (Christoffel/Uvarov transforms of the Chebyshev measure), so he may well know a proof.

## Lean check

`KrattenthalerHankel.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound).

* **Checked:** both corrected evaluations for all n ≥ 1 and all rational Y (`D_eq`, `E_eq`), in the explicit form with the signs (−1)^{⌊(n+1)/3⌋} and (−1)^{⌊n/6⌋} and the extra factors 2; and that (7.17) and (7.18) as printed are false (`printed717_false`, `printed718_false`). Both sides are polynomials in Y, so rational Y settles the identity for a variable Y.
* **Assumed:** nothing. The proof follows the text above, with Christoffel's theorem and the rank-one update proved in Lean. The arcsine measure is replaced by the linear functional with the same moments.
