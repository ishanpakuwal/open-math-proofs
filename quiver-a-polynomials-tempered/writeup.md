# Quiver A-polynomials are tempered: a conjecture of Noshchenko

**AI-assisted proof (Claude)**

**Source.** H. Noshchenko, *Combinatorics of Nahm sums, quiver resultants and the K-theoretic condition*, arXiv:2007.15398, JHEP 03 (2021) 236, Conjecture 4.1: "Quiver A-polynomials are tempered, for every choice of the adjacency matrix." It is stated again as an open conjecture in the author's later doctoral dissertation (Warsaw).

**Result.** The conjecture is true for every symmetric integer matrix C, of any size, when the parameters λ_i of the quiver A-polynomial are roots of unity, in particular for the principal specialization λ_i = 1. For arbitrary λ_i, which the paper's equation (1.6) allows, the statement fails (see below). The whole proof is checked in Lean. This is a mathematical statement from physics: quiver A-polynomials are plane curves that occur in the knots-quivers correspondence and in topological strings, and "tempered" is the K-theoretic condition under which such a curve is expected to be quantizable.

## Statement

Let C be a symmetric m × m matrix of integers. The Nahm equations are

z_i − 1 + (−1)^{C_ii} x_i ∏_j z_j^{C_ij} = 0 (i = 1,…,m), y = z₁⋯z_m, with all z_i ≠ 0.

The quiver resultant A(x₁,…,x_m,y) is the irreducible integer polynomial, unique up to sign, that vanishes whenever these equations have a common solution z. The quiver A-polynomial is A(x,y) = A(λ₁x,…,λ_m x, y). The Newton polygon is the convex hull of the exponents of A(x,y). For each edge, the face polynomial is Σ_k c_k τ^k, where the c_k are the coefficients of A(x,y) at the successive lattice points of the edge. A polynomial is tempered if all roots of its face polynomials are roots of unity.

**Theorem.** If C is symmetric and λ₁,…,λ_m are roots of unity (in particular for the principal specialization λ_i = 1), then A(x,y) is not zero and is tempered.

**General form.** Let H be a subgroup of ℂˣ such that ℂˣ/H is not a torsion group. If all λ_i lie in H, then every root of every face polynomial has a positive power in H. With H the unit circle: if all |λ_i| = 1, then all these roots lie on the unit circle.

**A condition on the λ_i is needed.** The paper allows any nonzero λ_i in the definition and uses the principal specialization when it discusses the conjecture. For arbitrary λ_i the statement fails already for one vertex with C = (1): there A(x,y) = 1 − y + λxy, and the edge from y to xy has the root 1/λ.

## Proof

The cancellation behind step 1 is known: when C is symmetric, the Steinberg relation makes Σ z_i ∧ (1 − z_i) vanish, and with it Σ z_i ∧ x_i. It goes back to Nahm's work on the Bloch group and is the standard way to show that varieties of this kind are K₂-Lagrangian (references below). At points where all z_i stay finite and nonzero, this already gives the K₂ condition for x and y. The part added here is the valuation argument in steps 2 to 5. It also covers components of the curve A(x,y) = 0 on which some z_i goes to 0 or infinity when the x_i are set to λ_i x.

1. **A relation from symmetry.** Let K be a field with a valuation ring B, and let χ, ψ be homomorphisms from Kˣ to ℚ such that ψ is trivial on the units of B and χ is trivial on 1 + 𝔪, where 𝔪 is the maximal ideal of B. If z and 1−z are nonzero, then χ(z)ψ(1−z) = ψ(z)χ(1−z). (This is the Steinberg relation for the tame symbol. Look at the cases z ∈ 𝔪, z ∈ 1 + 𝔪, z a unit otherwise, and z ∉ B.) Now let z_i, x_i in K satisfy the Nahm equations, so that 1 − z_i = ±x_i ∏_j z_j^{C_ij}. Insert this and sum over i. The terms with C_ij cancel in pairs because C is symmetric, and what is left is

   Σ_i χ(z_i)ψ(x_i) = Σ_i ψ(z_i)χ(x_i).

2. **The generic solution.** Choose z₁,…,z_m in ℂ algebraically independent and solve for the x_i. The x_i are algebraically independent too: near z = 1 one has x_i = ±(1 − z_i) + higher order terms, so the lowest homogeneous part of a relation between the x_i would have to vanish. By Gauss's lemma every integer polynomial that vanishes at (x₁,…,x_m,y) is then a multiple of A.

3. **From a root to a valuation.** Fix integer weights a for every x_i and b for y, and let in(A) be the part of A of lowest weight. Suppose in(A) vanishes at (λ₁c,…,λ_m c, d) with λ_i ∈ H and c, d ≠ 0. Put K = ℂ((T)), and send X_i to x_i T^{−a} and Y to y T^{−b}. By step 2, a polynomial in T, X_i, Y that becomes zero in K also vanishes at the point T = 0, X_i = λ_i c, Y = d. So there is a valuation ring B of K in which T lies in 𝔪, the elements x_i T^{−a} and y T^{−b} are units, and their residues can be compared with λ_i c and d.

4. **Conclusion.** Suppose no positive power of r = c^b d^{−a} lies in H. Since ℚ is divisible, there is a homomorphism χ₀ from ℂˣ to ℚ that is trivial on H with χ₀(r) ≠ 0. It extends to a χ as in step 1, with χ(x_i) = χ₀(c) + aχ(T) and χ(y) = χ₀(d) + bχ(T). There is also a ψ as in step 1 with ψ(T) ≠ 0, and ψ(x_i) = aψ(T), ψ(y) = bψ(T). None of the values at x_i depends on i. Since y = z₁⋯z_m, step 1 becomes χ(y)·aψ(T) = ψ(y)·χ(x_i), that is ψ(T)·(aχ₀(d) − bχ₀(c)) = 0. Hence χ₀(r) = 0, a contradiction. So some positive power of c^b d^{−a} lies in H.

5. **Back to the Newton polygon.** The lowest part of A for the weights (a,…,a,b) ≠ 0 does not cancel when x_i = λ_i x is inserted. Otherwise step 4 would apply to all c and d, and every nonzero complex number would have a power in H. This shows A(x,y) ≠ 0, and that an edge of the Newton polygon with primitive direction (u,v) carries the lowest part of A for the weights a = −v, b = u. If τ is a root of its face polynomial, choose c, d with c^u d^v = τ. Then in(A) vanishes at (λ₁c,…,λ_m c, d), and step 4 gives a power of c^b d^{−a} = c^u d^v = τ in H. ∎

## What was known, and credits

- Noshchenko's paper derives the conjecture for quivers with two vertices (Corollary 5.1) and for C = diag(α,…,α) of any size (Section 7), by tropical methods and mixed subdivisions. It also shows there that the face polynomials are products of binomials. The proof here gives roots of unity only, and does not recover this finer pattern.
- Quiver A-polynomials: M. Panfil, M. Stošić, P. Sułkowski, arXiv:1802.04573; H. Larraguível, D. Noshchenko, M. Panfil, P. Sułkowski, arXiv:2005.01776.
- The cancellation of Σ z_i ∧ (1 − z_i) for a symmetric matrix: W. Nahm, arXiv:hep-th/0404120; see also F. Calegari, S. Garoufalidis, D. Zagier, arXiv:1712.04887, Section 1.3. The same Steinberg cancellation shows that related varieties are K₂-Lagrangian in T. Dimofte, M. Gabella, A. Goncharov, arXiv:1301.0192, Section 4, and in G. Schrader, L. Shen, E. Zaslow, arXiv:2302.00159, Section 1. M. Kontsevich and Y. Soibelman, arXiv:2402.07343, Section 9.7, describe the solutions of Nahm-type equations with a symmetric matrix as intersections of two Lagrangian subvarieties. We did not find the conjecture stated or proved in these papers.
- The equivalence of "tempered" with a condition in K₂ is quoted in the source, equation (3.14).
- Tempered polynomials and tame symbols: F. Rodriguez-Villegas; D. Boyd, F. Rodriguez-Villegas, N. Dunfield, arXiv:math/0308041. Their role in quantization: S. Gukov, P. Sułkowski, arXiv:1108.0002.
- We found no earlier proof of the conjecture. We searched GitHub, Zenodo and DataCite records, papers citing the source, the author's later papers, and the dissertation. The dissertation says that the statement is proved for diag(α,…,α) and not for an arbitrary quiver, with "substantial evidence" for the general case (its last part was read only through an automatic summary).

**Remark on the definition.** The introduction of the paper defines the quiver resultant as the irreducible polynomial above, and the Lean file uses that definition. Section 4 obtains the same polynomial by setting coefficients in a sparse mixed resultant. That resultant is irreducible and is determined by its restriction to these coefficients, because rescaling the z_i and the equations brings every system to this form. So the two definitions agree.

## Lean

`lean/QuiverTempered.lean` (Lean 4.36.0, Mathlib v4.36.0) proves everything with no assumptions and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

- Definitions: `Nahm`, `IsQuiverResultant`, `quiverA`, `IsEdge`, `facePoly`, `IsTempered`.
- `quiverA_tempered`: the conjecture, for λ_i roots of unity. `quiverA_tempered_principal`: the case λ_i = 1.
- `quiverA_unit_circle` and `face_roots`: the case |λ_i| = 1 and the general form.
- `exists_isQuiverResultant` and `isQuiverResultant_unique`: the quiver resultant exists for every C and is unique up to sign.

The counterexample for general λ_i is by hand (one line above).

## Computer check

`check.py` (about two seconds) computes A by exact elimination for all 726 symmetric 2 × 2 matrices with entries from −4 to 6 and for 12 matrices of size 3 × 3. All 3,324 face polynomials are products of cyclotomic polynomials. It also shows a failure for λ = (3, 1). Output: `check_output.txt`.
