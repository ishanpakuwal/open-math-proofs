# Signs and integrality of the h-coefficients of Ψ_n (Martin–Morin–Wagner, Conjectures 6 and 7)

**AI-assisted proof (Claude)**

**Status: both conjectures proved, for every n.** The integrality statement is proved in a stronger form: ξ(µ, i, j) · ∏_k m_k(µ)! is an integer, where m_k(µ) is the number of parts of µ equal to k.

## The question

J. L. Martin, M. Morin and J. D. Wagner, *On distinguishing trees by their chromatic symmetric functions*, arXiv:math/0609339 (J. Combin. Theory Ser. A 115 (2008)), end of Section 2.

For a tree T with n vertices, the *connector polynomial* K_T(x, y) is a polynomial invariant of T. The paper's Theorem 1 recovers it from the chromatic symmetric function X_T as K_T(x, y) = ⟨Ψ_n(x, y), X_T⟩, where

Ψ_n(x, y) = Σ_{a>0} Σ_{b≥0} x^a y^b Σ_{λ⊢n} ψ(λ, a, b) p_λ / z_λ,
ψ(λ, a, b) = (−1)^{a+b} C(ℓ−1, ℓ−n+a+b) Σ_{k=1}^{ℓ} C(λ_k − 1, a),  ℓ = ℓ(λ).

Write Ψ_n(x, y) = Σ_{i,j} Σ_{µ⊢n} ξ(µ, i, j) x^i y^j h_µ in the complete homogeneous basis.

- **Conjecture 6 (Positivity).** (−1)^{ε(µ)} ξ(µ, i, j) ≥ 0, where ε(µ) is the number of even parts of µ.
- **Conjecture 7 (z-Integrality).** ξ(µ, i, j) z_µ is an integer.

The authors checked both for n ≤ 20 and wrote that they knew no combinatorial interpretation of these numbers.

Note that (−1)^{ε(µ)} = (−1)^{n−ℓ(µ)}, because n − ℓ(µ) = Σ(µ_k − 1).

## Step 1: a generating function for Ψ_n

Fix a ≥ 1 and b ≥ 0, and put d = n − 1 − a − b. Since C(ℓ−1, ℓ−n+a+b) = C(ℓ−1, d), the factor depending on ℓ is C(ℓ−1, d). It vanishes when d < 0 and when d > ℓ − 1.

Let L(u) = Σ_{r≥1} p_r u^r / r = log H(u), where H(u) = Σ_{i≥0} h_i u^i. For any weights c_r,

exp( Σ_r c_r p_r u^r / r ) = Σ_λ (∏_k c_{λ_k}) p_λ u^{|λ|} / z_λ.

Put c_r = t + s·g(r) and differentiate in s at s = 0. This gives

Σ_λ t^{ℓ(λ)−1} (Σ_k g(λ_k)) p_λ u^{|λ|}/z_λ = G(u) e^{tL(u)},  where G(u) = Σ_r g(r) p_r u^r / r.

Take g(r) = C(r−1, a), set t = 1 + s, and extract [s^d], using C(ℓ−1, d) = [s^d](1+s)^{ℓ−1}. Since [s^d] e^{(1+s)L} = H L^d / d!,

**(1)**  [x^a y^b] Ψ_n = (−1)^{a+b} [u^n] G_a(u) H(u) L(u)^d / d!,  where G_a(u) = Σ_r C(r−1, a) p_r u^r / r.

## Step 2: the signed h-expansion

Treat h_1, h_2, … as independent variables, and let A(v) = Σ_{i≥1} h_i v^i and Λ(v) = Σ_{m≥1} A(v)^m / m = −log(1 − A(v)). Let λ_r = [v^r] Λ, and define

Γ_a(v) = Σ_{r≥1} C(r−1, a) λ_r v^r.

**Claim.** Σ_µ (−1)^{n−ℓ(µ)} ξ(µ, a, b) h_µ = [v^n] Γ_a(v) (1 − A(v)) Λ(v)^d / d!.

*Proof.* The ring map h_i ↦ (−1)^{i+1} h_i multiplies h_µ by (−1)^{n+ℓ(µ)} = (−1)^{n−ℓ(µ)}. It sends H(u) to 1 − A(−u), L(u) to −Λ(−u), and the coefficient [u^r]L to −(−1)^r λ_r, so it sends G_a(u) to −Γ_a(−u). Apply it to (1), and use [u^n] F(u) = (−1)^n [v^n] F(−v). The result is

(−1)^{a+b} (−1)^n [v^n] (−Γ_a(v)) (1 − A(v)) (−Λ(v))^d / d!,

and the total sign is (−1)^{a+b+n+1+d} = +1, because a + b + d = n − 1. ∎

(formula_check.py confirms the Claim against the definition of ψ, by expanding p_λ in the h-basis, for n = 3, 4, 5, 6.)

## Step 3: positivity (Conjecture 6)

Λ^d/d! has nonnegative coefficients. So it suffices to show that Γ_a(1 − A) = Γ_a − Γ_a A has nonnegative coefficients. Fix a monomial h_M, where M is a multiset of positive integers with sum r and L elements. Let N_M be the number of distinct arrangements of M. The coefficient of a monomial in A^m is the number of words with that content, so [h_M]Λ = N_M/L, and

[h_M] Γ_a = C(r−1, a) N_M / L.

For L ≥ 2, the coefficient of h_M in Γ_a A comes from choosing one element i of M for the factor A. Since N_{M∖i} = N_M m_i / L, where m_i is the multiplicity of i in M,

[h_M] Γ_a A = (N_M / L) · (1/(L−1)) Σ_{j=1}^{L} C(r − 1 − i_j, a),

where i_1, …, i_L are the elements of M listed with multiplicity. For L = 1 there is no such term.

Because a ≥ 1, the ratio C(m, a)/m = C(m−1, a−1)/a is nondecreasing in m. So, for 0 ≤ m ≤ r − 1, C(m, a) ≤ (m/(r−1)) C(r−1, a). Hence

Σ_j C(r−1−i_j, a) ≤ C(r−1, a) · Σ_j (r−1−i_j)/(r−1) = C(r−1, a) · ((L−1)(r−1) − 1)/(r−1) ≤ (L−1) C(r−1, a).

Therefore [h_M] Γ_a(1−A) = (N_M/L)·[ C(r−1, a) − (1/(L−1)) Σ_j C(r−1−i_j, a) ] ≥ 0. With the Claim, this gives (−1)^{n−ℓ(µ)} ξ(µ, a, b) ≥ 0 for all µ, a, b, which is Conjecture 6. (The pairs with a = 0 do not occur in Ψ_n.) ∎

## Step 4: integrality (Conjecture 7, stronger form)

For µ with multiplicities m_k, write µ! = ∏_k m_k!. Say a series F in the h_i is *EGF-integral* if µ! [h_µ]F ∈ Z for every µ.

- *Products.* If F and G are EGF-integral, so is FG, because µ!/(α! β!) = ∏_k C(m_k(µ), m_k(α)) is an integer whenever α ∪ β = µ.
- *Factors.* 1 − A is EGF-integral. For Λ, M! [h_M]Λ = M! N_M / L = (L−1)!. For Γ_a, the value is C(r−1, a)(L−1)!.
- *The factor Λ^d/d!.* Label the atoms: for each k, take m_k atoms of type k. By the product rule, µ! [h_µ] Λ^d counts the ordered d-tuples of disjoint nonempty blocks covering the atoms, each block with a cyclic order, since a block with L atoms has (L−1)! cyclic orders. The blocks are nonempty and disjoint, so they are distinct, and every unordered set of d cycles arises from exactly d! orderings. So µ! [h_µ] Λ^d/d! is an integer.

So Γ_a (1−A) Λ^d/d! is EGF-integral. By the Claim, µ! ξ(µ, a, b) ∈ Z. Since z_µ = ∏_k k^{m_k} m_k! is a multiple of µ!, the number ξ(µ, a, b) z_µ is an integer, which is Conjecture 7. ∎

## Remark

Steps 3 and 4 give an explicit nonnegative expression for (−1)^{ε(µ)} ξ(µ, a, b) · µ! as a count of labelled cycle structures, minus a correction term that Step 3 shows is smaller. A bijective interpretation that avoids the subtraction, which the authors asked for, was not attempted.

## Checks (computation)

- formula_check.py computes Ψ_n directly from the definition of ψ, with p_r expanded in the h-basis, and compares the signed coefficients with the formula of Step 2. They agree for n = 3 to 6.
- positivity_integrality_check.py computes every coefficient (−1)^{ε(µ)} ξ(µ, a, b) from the formula of Step 2, in exact rational arithmetic, for n = 4, 6, 8, 10, 12 (3,356 nonzero coefficients at n = 12). None is negative, every ξ z_µ is an integer, and so is every ξ · µ!.

## Earlier claims

Searched: GitHub code search (author names, "connector polynomial", title), Zenodo, the 10m-u catalog, the kolinhuang0427 README, Martin's author copy of the paper (which still states both as conjectures), his 2024 SIAM talk on chromatic symmetric functions of trees (it does not mention them), and the citing papers arXiv:2308.03980 and arXiv:2611.18940 (neither mentions them). No proof or claim was found. The journal version was not read.

## Lean check

PsiCoefficients.lean (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound). Nothing is assumed. The main theorems are `MMW.conjecture6`, `MMW.conjecture7` and `MMW.conjecture7_strong`, and `MMW.Link.xi_unique` ties the numbers ξ to the paper's definition of Ψ_n in symmetric functions.

**Checked in Lean.** For every n, every partition µ of n and all i, j:
- Conjecture 6: (−1)^{ε(µ)} ξ(µ, i, j) ≥ 0, where ε(µ) is the number of even parts of µ.
- Conjecture 7: ξ(µ, i, j) z_µ is an integer.
- The stronger form: ξ(µ, i, j) ∏_k m_k(µ)! is an integer.

**How Ψ_n is written in Lean.** The h_i are independent variables, and p_r is defined from them by Newton's identities, written as Σ_r p_r u^{r−1} = H′(u)/H(u). Lean checks that r h_r = Σ_{i=1}^{r} p_i h_{r−i}. Then ψ(λ, a, b), z_λ and p_λ are written exactly as in the paper, with partitions taken from Mathlib. ξ(µ, i, j) is the coefficient of h_µ in Σ_λ ψ(λ, i, j) p_λ/z_λ when i ≥ 1, and 0 when i = 0.

**Link with the paper's definition (checked in Lean).** The last section of the file uses Mathlib's symmetric polynomials in N variables, with Mathlib's h_k (`hsymm`) and p_r (`psum`). Lean proves:
- the generating function of the h_k is ∏_j 1/(1 − x_j t), and its logarithmic derivative is Σ_r p_r t^{r−1}, so the p_r defined above become Mathlib's power sums when h_i is replaced by Mathlib's h_i (`ev_p`);
- hence Σ_λ ψ(λ, i, j) p_λ/z_λ = Σ_µ ξ(µ, i, j) h_µ in N variables, for every N (`psi_h_expansion`);
- for N ≥ n the h_µ with µ ⊢ n are linearly independent (`hsymmPart_indep`). The proof uses Newton's identities for the e_k (Mathlib), the identity H(t)E(−t) = 1, the involution exchanging the h_i and e_i, and Mathlib's fundamental theorem of symmetric polynomials (the e_1, …, e_N are algebraically independent);
- so ξ(µ, i, j) is the one and only coefficient of h_µ in Ψ_n (`xi_unique`).

Since symmetric functions of degree n are determined by their images in N ≥ n variables, this is the h-expansion of Ψ_n as defined in the paper.

**The proof** follows Steps 1–4 above. Step 1 compares a recursion over partitions (remove one part) with the derivative of G_a H L^d/d!. In Step 2, Λ = −log(1 − A) is defined by substitution into a power series. Step 3 expands Γ_a(1 − A) over tuples, averages over which entry is distinguished, and uses the binomial inequality. Step 4 uses the multinomial theorem for A^k/k! and shows that k! times the coefficient of x^k in (−log(1 − x))^d/d! is an integer. Lean found no error in the write-up.

**By hand or by script.** Only the computer checks in "Checks (computation)", and the standard remark that a symmetric function of degree n is determined by its image in N ≥ n variables (the Lean link is stated in N variables).
