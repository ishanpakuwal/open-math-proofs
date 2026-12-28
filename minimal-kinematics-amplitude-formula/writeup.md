# The minimal-kinematics amplitude formula of Cachazo and Early

**AI-assisted proof (Claude)**

**Source.** F. Cachazo and N. Early, *Minimal Kinematics: An All k and n Peek into Trop⁺G(k,n)*, arXiv:2003.07958, SIGMA 17 (2021), 078. From the abstract: "We conjecture an explicit formula for m_n^(k)(I,I) which we have checked analytically through n = 10 for all k."

**Result.** The formula is true for all k ≥ 2 and n ≥ k + 2. This is a mathematical statement from physics: it evaluates a rational function defined by the scattering equations.

## Setting

Take n points in CP^(k−1), with minors |a₁,…,a_k|. The *minimal kinematics* uses distinct parameters x₁,…,x_{n−1} and the potential S = Σ s_B log|B|, where the only nonzero invariants are, with indices modulo n−1,

- s_{i,i+1,…,i+k−1} = x_i − x_{i+k−1},
- s_{i,i+1,…,i+k−2,n} = x_{i+k−1} − x_{i−1}.

The generalized biadjoint amplitude of Cachazo, Early, Guevara and Mizera is the sum of PT²/det′Φ over the critical points of S. Here PT is the product of the n cyclic minors, inverted, and det′Φ is the reduced determinant of the Hessian: delete the rows and columns of k+1 points, take the determinant, and divide by the square of the product of the k+1 minors of the deleted points.

Write C^(l) for the product over i modulo n−1 of (x_i − x_{i+l}), each factor with the smaller label first, and R for the ratio of minors in equation (2.5) of the paper.

**Theorem.** Let k ≥ 2, n ≥ k+2, and let x₁,…,x_{n−1} be distinct elements of a field.

1. With the first k points and the last point fixed as in (4.2) of the paper, S has exactly one critical point, the Veronese configuration (1, x_i, x_i², …, x_i^(k−1)) for i < n, with point n equal to (0,…,0,1).
2. (Equation 5.1) det′Φ = ε / Π_{l=1}^{k−1} (C^(l))^(2k−1−2l).
3. (Equation 2.4) The amplitude is ε · R² / Π_{l=1}^{k−1} C^(l).

Here ε = (−1)^((k−1)(n−k−1)).

**About the sign and the notation.**

- The paper does not discuss an overall sign. ε appears because Φ is the Hessian of S itself; with the Hessian of −S there is no sign. For k = 2 and n = 4 to 7 the script confirms that the sum over planar cubic diagrams is R²/C^(1), with no extra sign.
- The product runs over all i modulo n−1, as in the paper's explicit k = 3 formula. For small n (n ≤ 2k−1) some pairs then occur twice. Reading the paper's circulant graph as a plain set of edges would drop the repeats and give a wrong formula there.

## Proof

Put k = m+1 and N = n−1. Let om_i(X) = Π_{r<m} (X − x_{i+r}).

**Second derivatives.** For a window B with dual basis ℓ, the second derivative of log|B| in the directions of points a and b is −ℓ_b ⊗ ℓ_a. At the Veronese configuration the ℓ are Lagrange polynomials of the window.

**Key identity.** The Lagrange polynomials of a window of m+1 points and of its two sub-windows of m points satisfy (x_i − x_{i+m}) ℓ^{[i,i+m]} = (X − x_{i+m}) ℓ^{[i,i+m−1]} − (X − x_i) ℓ^{[i+1,i+m]}. With the minimal kinematics the sum over all windows telescopes. In coordinates related to the original ones by a triangular matrix of determinant 1, it gives

Φ = −R (L ⊗ 1),

where L is the N × N matrix whose i-th row is the difference of the divided differences on the windows starting at i and i−1, and R has the entries N^i_p[c] · ℓ^i_p[c′], with N^i_p = om_i/(X − x_p).

**Kernels.** L kills the Vandermonde matrix V (entries x_b^j, j ≤ m), and its left kernel is spanned by the coefficients O of the om_i. Moreover (Vᵀ ⊗ 1) R = K (Oᵀ ⊗ 1), where K is a constant integer matrix given by (Y^j om(X) − X^j om(Y))/(X − Y). Its determinant is 1: after exchanging the two members of ordered pairs of distinct indices it is triangular with ±1 on the diagonal.

**Reduced determinant.** Linear algebra with these kernels gives, for any deleted set of k labels A (and n),

det(minor of R(L⊗1)) · det(OᵀU)^m = det(V_A)^(2m) · det R · det(L + U P)^m, with P V = 1.

Both remaining determinants are products of triangular ones. With E = Π_l C^(l) and W the product of the Vandermonde determinants of the windows of m points, det R = ± E^(m−1)/W² and det(L + UP)/det(OᵀU) = ± 1/E. So det′Φ = ± 1/(E W²), which is (5.1). All signs are tracked and combine to ε.

**Uniqueness.** At any critical point let H_i be the linear form that vanishes on the points i, …, i+m−1 and equals 1 on point n. The critical equations at point a are equivalent to a linear recurrence of order m, with nonzero end coefficients, for the forms T_i = (x_i − c) H_{i+1} − (x_{i+m} − c) H_i, for every constant c. The solution space has dimension at most m, but the T_i depend on a vector in dimension m+1, so some nonzero vector kills them all. For c = x_b this vector must be proportional to point b. Hence H_i(v_b) = μ_b om_i(x_b) for all i, and this forces the Veronese configuration.

**Amplitude.** The squared Parke–Taylor factor is R²/(E² W²), so PT²/det′Φ = ε R²/E.

## Lean

`lean/MinimalKinematics.lean` (Lean 4.36.0, Mathlib v4.36.0) proves all three parts, over every field, with nothing assumed: theorems `solutions`, `reduced_determinant` and `amplitude`. They use only the axioms propext, Classical.choice and Quot.sound.

In the file k = m+1, n = N+1 and the labels 1,…,n−1 are elements of ZMod N. The first and second derivatives of S are defined through the formal partial derivatives of the minors as polynomials in the coordinates z_{a,i}. A configuration counts as a solution when the 2(n−1) minors that occur in S are nonzero and all first derivatives vanish. The deleted labels are the point n and any k other points, the same for rows and columns; that other choices give the same value is the standard fact quoted in the paper, and is not used.

`check.py` recomputes the first and second derivatives, the reduced determinant and the amplitude from the definitions in exact arithmetic for nine pairs (k, n) up to (5, 7), compares k = 2 with the diagram sum for n = 4 to 7, and confirms uniqueness by a Gröbner basis for (2,5), (2,6) and (3,6). All agree (`check_output.txt`).

## What is not covered

- The amplitude is defined, as in the paper, by the scattering equations. Its equality with the sum over generalized Feynman diagrams for k ≥ 3 is a separate statement and is not proved here.
- The paper's other conjectures are not addressed here. Conjecture 9.1, on the planar basis, is proved in a companion write-up, [The planar basis on minimal kinematics](../minimal-kinematics-planar-basis/writeup.md). The one on multidimensional Catalan numbers was settled by Early (arXiv:2106.07142), whose abstract states that the planar-kinematics amplitude is the multidimensional Catalan number.

## Earlier work

- Cachazo and Early state the formula, argue for (5.1) from its poles, working out k = 2, and evaluate it for all (k, n) up to (5, 10). Uniqueness of the solution is their result: Section 4 of the paper gives the argument for k = 5 and says it is general. The proof here is a different one and covers all k in Lean.
- Early, Pfister and Sturmfels, *Minimal kinematics on M_{0,n}* (arXiv:2402.03065), treat k = 2 for all minimal kinematics, including the Hessian.
- The same authors ask in Question 5.9 for the case of general k: which kinematics have a single critical point there. That is a broader question and is not answered here.
- Giménez Umbert and Sturmfels, *Splitting CEGM amplitudes* (arXiv:2501.10805), is the closest work. Their equation (5.8) evaluates the amplitude for all k and n on a different subspace with a single critical point, "split kinematics", and they note that this proves Conjecture 10.25 of Cachazo and Early (arXiv:2010.09708). It does not contain (2.4): for (k,n) = (3,6) their formula has at most 6 different linear factors in the denominator, while (2.4) in lowest terms has 7.
- The generalized amplitudes are due to Cachazo, Early, Guevara and Mizera (arXiv:1903.08904).

We found no earlier proof. The search covered GitHub issues and READMEs, DataCite and Zenodo records, and the text of 19 of the 21 papers that OpenAlex lists as citing the source. The two not read are a University of Michigan thesis (doi 10.7302/7359) and the introduction of a Springer book.
