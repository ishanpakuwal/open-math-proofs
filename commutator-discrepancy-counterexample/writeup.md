# A counterexample to the commutator–discrepancy conjecture of Habib Zadeh and Sra

**AI-assisted proof (Claude)**

**Source.** P. Habib Zadeh and S. Sra, *Introducing discrepancy values of matrices with application to bounding norms of commutators*, arXiv:2111.11855 (v3, June 2022); Linear Algebra and its Applications (2022). Conjecture 7.1:

> For n × n matrices A and B, σ([A,B]) ≺_w 2 δ(A) δ(B),

where σ is the vector of singular values, δ the vector of discrepancy values (entrywise product, both sorted decreasingly), and ≺_w is weak majorization: Σ_{i≤k} σ_i([A,B]) ≤ 2 Σ_{i≤k} δ_i(A) δ_i(B) for every k. The paper proves it for n = 2, when one of A, B is Hermitian (Theorem 5.5), and when one of them has zero–one discrepancy values (Remark 5.3). The general case is stated as open. Google DeepMind's formalization (formal-papers-2021) also lists it as open and proves only n ≤ 2.

**Result.** The conjecture is false for n = 3. Take the Gaussian-integer matrices

```
A = [ 13+8i   -7+15i   -3+24i ]      B = [  -9-24i   -9-8i   -10-17i ]
    [  3+3i    1+8i    -6+21i ]          [ -10+3i  -26-11i    9-17i ]
    [ -6-13i   -22i    30-5i  ]          [ -21-3i   -6+18i   39+7i  ]
```

Then, for k = 3 (the trace norm),

  Σ_{i≤3} σ_i([A,B]) = ‖[A,B]‖\_\* ≥ 6218.277,  while  2 Σ_{i≤3} δ_i(A) δ_i(B) ≤ 6206.445.

The weak majorization therefore fails at its last partial sum. The first two partial sums do hold (3120.4 ≤ 4335.0 and 6107.6 ≤ 6189.0).

## Two readings of the discrepancy values

Write ‖X‖\_(k) for the Ky Fan k-norm (the sum of the k largest singular values).

* **Definition 3.1 (the paper's definition).** s_k(A) = max Σ_{j≤k} Re⟨A x_j, y_j⟩ over orthonormal x_1..x_k and orthonormal y_1..y_k with Σ⟨x_j, y_j⟩ = 0. Equivalently, the maximum of Re tr(AM) over M = Σ x_j y_j\* with tr M = 0.
* **Min formula.** s_k^min(A) = min_α ‖A − αI‖\_(k). The paper's Theorem 4.3 asserts that s_k = s_k^min. Google DeepMind's Lean formalization defines the seminorm this way.

In both readings δ_k = s_k − s_{k−1} (with s_0 = 0), sorted decreasingly. Theorem 4.3 is **not** true in general (see the remark below), so we certify the counterexample separately under each reading.

## Certificate under the min formula (verify.py, exact arithmetic)

1. **Upper bounds.** For any rational α, s_k^min(A) ≤ ‖A − αI‖\_(k). The singular values are isolated rigorously, as roots of the characteristic polynomial of (A − αI)\*(A − αI) (sympy root isolation, width 1e-30).
2. **Lower bounds.** By weak duality, Re tr(AM) = Re tr((A − αI)M) ≤ ‖A − αI‖\_(k) for every α, whenever M is traceless with ‖M‖ ≤ 1 and ‖M‖\_\* ≤ k. So any such M gives s_k^min ≥ Re tr(AM). We take a rational M near the optimum, make it exactly traceless, bound its norms rigorously and scale it to be feasible.
3. **The bound.** With all six seminorms pinned to intervals of width below 1e-6, we maximise 2Σ(s_i(A) − s_{i−1}(A))(s_i(B) − s_{i−1}(B)) over the box. It is linear in each variable, so the 64 vertices suffice. The result is RHS ≤ 6206.4446.
4. **The left side.** The exact singular values of [A,B] give LHS ≥ 6218.2770.

## Certificate under Definition 3.1 (verify_def31.py, exact arithmetic, no use of Theorem 4.3)

Let S_k be the rigorous upper bounds from step 1 above. They also bound the Definition 3.1 values: if Σ⟨x_j, y_j⟩ = 0, then Σ⟨A x_j, y_j⟩ = Σ⟨(A − αI)x_j, y_j⟩ ≤ ‖A − αI‖\_(k).

For lower bounds we construct explicit feasible systems in exact arithmetic (lower_exact.py):

* k = 1: two columns of an exact unitary obtained from a Cayley transform of a rational Hermitian matrix;
* k = 2: M = V T U\*, where V and U are exact isometries and T is an exact 2×2 unitary solving tr(T U\*V) = 0 (the solution involves one square root);
* k = 3: M = e^{iφ} X diag(1, ω, ω²) X\*, with X an exact unitary, ω = e^{2πi/3}, and e^{iφ} a rational point on the unit circle.

In each case tr M = 0 is verified symbolically. This gives L_1(A) = 45.4381, L_2(A) = 66.7494, L_1(B) = 47.7018, L_2(B) = 91.1936 and L_3(B) = 96.5585. The true values satisfy L_k ≤ s_k ≤ S_k.

The rest of the argument is as follows. Write a_k = s_k(A) − s_{k−1}(A), b_k = s_k(B) − s_{k−1}(B), and D_k = S_k(A) − S_{k−1}(A).

1. The bounds show that b_1 ≥ b_2 ≥ b_3 ≥ 0, from 2L_1(B) ≥ S_2(B), 2L_2(B) ≥ S_1(B) + S_3(B) and L_3(B) ≥ S_2(B).
2. They also show that a_1 ≥ a_2 ≥ a_3. Here a_3 may be negative; in fact it is, see below. So both vectors are already in decreasing order.
3. By Abel summation, Σ a_i b_i = Σ_k s_k(A)(b_k − b_{k+1}) with b_4 = 0. Every coefficient is ≥ 0, so this is at most Σ_k S_k(A)(b_k − b_{k+1}) = Σ D_i b_i.
4. D is decreasing and nonnegative. The same summation in the other variable gives Σ D_i b_i ≤ Σ D_i (S_i(B) − S_{i−1}(B)).

Hence 2Σ δ_i(A)δ_i(B) ≤ 6206.4446 < 6218.2770 ≤ ‖[A,B]‖\_\*. Numerically the Definition 3.1 values are s_3(A) ≈ 66.6855 < s_2(A) ≈ 66.7494, so δ_3(A) ≈ −0.064 < 0. Under this reading the violation is slightly larger.

## Remarks

* **Theorem 4.3 fails for k = n = 3.** Take A = diag(1, −1, 0). Then s_3^min(A) = 2, at α = 0, but under Definition 3.1 s_3(A) = √3.
  * Proof: a traceless 3×3 unitary is M = e^{iφ} X diag(1, ω, ω²) X\*. Then M_11 − M_22 = e^{iφ} Σ_j d_j c_j, where d_j are the cube roots and c_j = |X_1j|² − |X_2j|² ∈ [−1, 1] with Σ c_j = 0.
  * The set of such c is a hexagon whose vertices are the six permutations of (1, −1, 0), and Re(e^{iφ}Σ d_j c_j) is linear in c. So the maximum is at most max |d_i − d_j| = √3, and the diagonal choice attains √3.
  * So δ_3(A) = √3 − 2 < 0. This contradicts the paper's formula (4.10) for Hermitian matrices (δ_3 = 0 for odd n) and its claim that δ ≥ 0.
  * The slip is in Lemma 2: the traceless part of Conv(P_k) has extreme points outside P_k^0. Here diag(0, 1, −1) has rank 2.
  * This defect was already found by Google DeepMind's formalization (formal-papers-2021, README note 3, same example). They repaired it by defining the seminorm through the min formula. Their formal statement of Conjecture 7.1 therefore uses the min reading, which our first certificate refutes.
  * We did not examine k < n. For our matrices, the k = 1 and k = 2 values agree under the two readings to 1e-7. The published LAA version was not read, so we cannot say whether it differs from arXiv v3.
* **Theorem 5.5 (Hermitian case).** Its proof uses formula (4.10), so it is established for the min reading. A quick numerical test under Definition 3.1 (60 random Hermitian A and complex B, n = 3) found no violation.

* The counterexample was found by a hill-climbing search over pairs of 3 × 3 complex matrices, and then rounded to Gaussian integers. An earlier, unrounded example was confirmed independently by direct minimisation in α and by a semidefinite programme. Those two computations agreed to 1e-7.
* Searches over real 3 × 3 pairs and over Hermitian pairs (n ≤ 5) found no violation; the Hermitian case is the paper's Theorem 5.5 anyway. Whether the conjecture holds for real matrices, or for the partial sums k < n, is left open here.
* The weaker inequalities proved in the paper (Theorem 5.1, Corollary 5.2: σ([A,B]) ≺_w 2δ(A)σ(B)) are of course unaffected. For our example the bound with 2δ(A)σ(B) holds.

## Earlier work

* A GitHub code search for "discrepancy values" together with "commutator" finds only DeepMind's formalization, which treats the conjecture as open.
* A Zenodo search and a web search found no counterexample or proof.

## Lean check

`CommutatorDiscrepancy.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound).

* **Checked:** Conjecture 7.1 is false for the matrices A and B above, at k = 3, under both readings of the discrepancy values:
  * with the min formula s_k(A) = min_α ‖A − αI‖\_(k), the reading of Google DeepMind's formalization (`conjecture_false`);
  * with the paper's Definition 3.1 (`conjecture_false_def31`), stated for matrices whose discrepancy values are already in decreasing order, so sorting plays no role.
* **Assumed:** nothing. Singular values are Mathlib's `LinearMap.singularValues`. Ky Fan's inequality is proved in the file (`ky_fan`).
* The certificates are lighter than the ones above. Half-integer or integer values of α give upper bounds 2Σ δ_i(A)δ_i(B) ≤ 6214, against ‖[A,B]‖\_\* > 6217. Singular values are located by the signs of the characteristic polynomial of X\*X at three rational points. Under the min formula, the seminorms s_k are automatically increasing and concave in k (`disc_nonneg`, `disc_antitone`), so no lower bounds for them are needed. Under Definition 3.1, five small systems of Gaussian-integer vectors give the lower bounds that fix the order.
* **By script or by hand:** the sharper constants above, the failure of Theorem 4.3 for diag(1, −1, 0), and the searches.
