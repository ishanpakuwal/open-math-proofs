# Both gaps around Sparr's classes M_n are nonempty

**AI-assisted proof (Claude)**

**In short.** In his 1980 proof of Löwner's theorem, G. Sparr (Math. Scand. 47 (1980) 266–274) introduced classes M_n of functions on (0, ∞) with P_{n+1} ⊆ M_n ⊆ P_n, where P_n is the class of n-monotone (matrix monotone of order n) functions. Osaka, Silvestrov and Tomiyama write: "Proving that P_n \ M_n ≠ ∅ and M_n \ P_{n+1} ≠ ∅ for an arbitrary n is still an open problem" (arXiv math/0311072, 2003, Remark 3; repeated in arXiv math/0606421, Math. Scand. 100 (2007) 161–183). Sparr gave one function in P_2 \ M_2.

We prove:

- **Theorem A.** M_n \ P_{n+1} ≠ ∅ for every n ≥ 1.
- **Theorem B.** P_n \ M_n ≠ ∅ for every n ≥ 2. For n = 1 the gap is empty, because M_1 = P_1 (the monotone functions).

Both proofs use explicit rational functions. The 2007 paper also defines M_n(I) for bounded intervals I = [0, a) (its Definition 5.1, with the points λ_j taken in (0, a)), and lists the gap P_n(I) \ M_n(I) as open for bounded I too. Both theorems also hold for I = [0, a) and I = (0, a), for every a > 0 (Section "Bounded intervals"; also complete in Lean).

## Definitions

Put k_t(λ) = (tλ − 1)/(t + λ) for t > 0, and k_0(λ) = −1/λ. These are the extreme Pick functions on (0, ∞).

Sparr's class M_n is the set of real h on (0, ∞) such that, for all λ_1, …, λ_{2n} > 0 and real a_j with Σ a_j = 0,

  Σ_j a_j k_t(λ_j) ≥ 0 for all t > 0  ⇒  Σ_j a_j h(λ_j) ≥ 0.

P_n is the class of n-monotone functions. For the C^1 functions used here, h ∈ P_n if and only if every Löwner matrix [h[μ_i, μ_j]] of order n is positive semidefinite, where h[x, y] = (h(x) − h(y))/(x − y) and h[x, x] = h'(x).

For points Λ = {λ_j} write D_Λ(u) = ∏_j (u + λ_j)^{-1}.

## Two reformulations

Both reformulations are for h = Σ_k c_k k_{t_k}, a finite real combination with t_k ≥ 0. Put c'_k = c_k (1 + t_k²).

**(M) Sparr's condition.** Fix distinct λ_1, …, λ_m > 0 with m ≤ 2n. Vectors a with Σ a_j = 0 correspond one-to-one to polynomials P of degree ≤ m − 2, through

  Σ_j a_j/(u + λ_j) = −P(u) D_Λ(u).

A direct computation gives ⟨a, k_t⟩ = (1 + t²) P(t) D_Λ(t) (also for t = 0). So a is admissible if and only if P ≥ 0 on [0, ∞). Hence

  h ∈ M_n ⟺ Σ_k c'_k P(t_k) D_Λ(t_k) ≥ 0 for every such Λ and every P ≥ 0 on [0, ∞) of degree ≤ m − 2.

**(P) Löwner matrices.** Since k_t[x, y] = (1 + t²)/((t + x)(t + y)), the Löwner matrix of h on μ_1, …, μ_n is Σ_k c'_k v_k v_kᵀ with v_k = ((t_k + μ_j)^{-1})_j. Writing Σ_j ξ_j/(t + μ_j) = q(t)/∏_j(t + μ_j), with q an arbitrary polynomial of degree ≤ n − 1, gives

  ξᵀ L ξ = Σ_k c'_k q(t_k)² D_μ(t_k)²,  where D_μ(t)² = ∏_j (t + μ_j)^{-2}.

So P_n tests only squares q², at doubled points. M_n tests every polynomial that is nonnegative on [0, ∞). Such a polynomial is q_1(u)² + u q_2(u)², at 2n arbitrary points. The proofs below exploit both differences.

We use one elementary fact repeatedly. For c ≠ s and λ > 0, the ratio (s + λ)/(c + λ) lies strictly between 1 and s/c.

## Theorem A: M_n \ P_{n+1} ≠ ∅

Let n ≥ 1. Fix distinct t_1, …, t_n > 0, weights c_i > 0, and a point s > 0 different from all t_i. Put

  h_ε = Σ_{i=1}^n c_i k_{t_i} − ε k_s.

**h_ε ∉ P_{n+1} for every ε > 0.** On any n + 1 points, the Löwner matrix is G − ε(1 + s²) v_s v_sᵀ, where G = Σ c_i(1 + t_i²) v_{t_i} v_{t_i}ᵀ has rank ≤ n. The n + 1 vectors v_{t_1}, …, v_{t_n}, v_s are independent, because they form a Cauchy matrix with distinct nodes. So some y is orthogonal to every v_{t_i} but not to v_s, and yᵀ L y = −ε(1 + s²)⟨y, v_s⟩² < 0.

**h_ε ∈ M_n for small ε > 0.** By (M) we need

  ε(1 + s²) P(s) ≤ Σ_i c_i(1 + t_i²) ρ_i P(t_i),  where ρ_i = D_Λ(t_i)/D_Λ(s) = ∏_j (s + λ_j)/(t_i + λ_j).

Each factor of ρ_i is at least min(1, s/t_i), so ρ_i ≥ m_i := min(1, s/t_i)^{2n} > 0. It is therefore enough that ε(1 + s²) P(s) ≤ Σ_i w_i P(t_i), with w_i = c_i(1 + t_i²) m_i, for every P ≥ 0 on [0, ∞) of degree ≤ 2n − 2.

Let C be the closed cone of such P, and φ(P) = P(s) + Σ P(t_i). A nonzero P ∈ C cannot vanish at the n + 1 positive points s, t_1, …, t_n: each interior zero is double, which would need degree ≥ 2n + 2. So φ > 0 on C \ {0}, and {P ∈ C : φ(P) = 1} is compact. On this set, F(P) = Σ w_i P(t_i) is positive, again because P cannot vanish at all t_i. So F has a minimum f_0 > 0 there, and P(s) ≤ 1 ≤ F(P)/f_0. Hence every ε ≤ f_0/(1 + s²) works. ∎

(For n = 1 this is the elementary fact that c k_t − ε k_s is increasing for small ε, but not 2-monotone.)

## Theorem B: P_n \ M_n ≠ ∅ for n ≥ 2

Let n ≥ 2. Choose nodes 0 < b_1 < … < b_{n−1}, weights w_i > 0, a number δ ∈ (0, 1) and a point c with 0 < c < (1 − δ) b_1. Let ℓ_i be the Lagrange basis on b_1, …, b_{n−1} (degree n − 2), L_0 the Lagrange basis polynomial at the node 0 for the nodes {0, b_1, …, b_{n−1}}, and

  S = c² Σ_i ℓ_i(c)² (b_i/c)^{2n} / (w_i b_i²),  β = (1 − δ)/S,  W ≥ L_0(c)²/(δ S).

Define

  h = W k_0 + Σ_i (w_i/(1 + b_i²)) k_{b_i} − (β/(1 + c²)) k_c,

so that the weights c'_k are W at 0, w_i at b_i, and −β at c.

**h ∈ P_n.** By (P), with N = n points μ, positivity of the form Σ c'_k D(t_k) q(t_k)², where D = D_μ², is equivalent (Lagrange interpolation on the n nodes 0, b_1, …, b_{n−1}) to

  β D(c) [ L_0(c)²/(W D(0)) + Σ_i L_{b_i}(c)²/(w_i D(b_i)) ] ≤ 1,  with L_{b_i}(c) = (c/b_i) ℓ_i(c).

Now D(c)/D(0) ≤ 1, and D(c)/D(b_i) = ∏_j ((b_i + μ_j)/(c + μ_j))² < (b_i/c)^{2n}. So the left side is at most β(L_0(c)²/W + S) = (1 − δ)(L_0(c)²/(W S) + 1) ≤ (1 − δ)(1 + δ) < 1.

**h ∉ M_n.** Use (M) with P(u) = u r(u)², where deg r ≤ n − 2, so deg P ≤ 2n − 3 and P ≥ 0 on [0, ∞). The atom at 0 drops out, and

  Σ c'_k P(t_k) D_Λ(t_k) = Σ_i w_i b_i r(b_i)² D_Λ(b_i) − β c r(c)² D_Λ(c).

Choose r(b_i) = ℓ_i(c)/(w_i b_i D_Λ(b_i)). Then r(c) = T := Σ_i ℓ_i(c)²/(w_i b_i D_Λ(b_i)), and the sum equals T(1 − β c D_Λ(c) T). Let the 2n points of Λ tend to 0. Then D_Λ(c)/D_Λ(b_i) → (b_i/c)^{2n}, and

  β c D_Λ(c) T → β c Σ_i ℓ_i(c)² (b_i/c)^{2n}/(w_i b_i) ≥ β (b_1/c) S = (1 − δ) b_1/c > 1.

So for 2n distinct points close enough to 0 the sum is negative, and h ∉ M_n. ∎

**Mechanism.** The positive atom at 0 (the function −1/λ) is seen by the squares q² tested in P_n, but it is invisible to the polynomials u·r² that M_n also tests. Theorem A instead uses the fact that M_n tests only 2n points, while P_{n+1} effectively tests 2n + 2.

## Bounded intervals

Let a > 0 and I = [0, a) or (0, a). M_n(I) has the definition above with λ_1, …, λ_{2n} ∈ (0, a), and the test functions k_t, t > 0, unchanged (Definition 5.1 and Remark 5.2 of the 2007 paper). P_n(I) is the class of continuous f on I with f(A) ≤ f(B) whenever A ≤ B are Hermitian n × n matrices with spectra in I.

**Theorem A on I.** Take h_ε from Theorem A, restricted to I. Its poles are at −t_i and −s, so it is continuous on [0, a).

- h_ε ∈ M_n(I): the hypothesis of M_n(I) is the hypothesis of M_n((0, ∞)) for points that happen to lie in (0, a), and the conclusion is the same.
- h_ε ∉ P_{n+1}(I): take A = diag(μ_1, …, μ_{n+1}) with distinct μ_j ∈ (0, a/2), and B = A + δJ, J the all-ones matrix, with 0 < δ < a/(2(n + 1)), so that the spectrum of B lies in (0, a). For τ ≥ 0 and real v, the Sherman–Morrison formula gives v*(τ + B)^{-1} v = Σ_j v_j²/(τ + μ_j) − δπ_τ²/(1 + δσ_τ), with π_τ = Σ_j v_j/(τ + μ_j) and σ_τ = Σ_j 1/(τ + μ_j). Choose v by partial fractions so that π_{t_i} = 0 for every i and π_s ≠ 0 (possible because n + 1 > n). Then v*(h_ε(B) − h_ε(A))v = −ε(1 + s²) δ π_s²/(1 + δσ_s) < 0.

**Theorem B on I.** Let h be the function of Theorem B, and let Λ, a be a certificate for h ∉ M_n((0, ∞)) with all points λ_j in (0, a). Such a certificate exists for every a > 0: in the Lean version below the points can be scaled down by any factor θ ∈ (0, 1], because the proof only uses ∏_j (1 + λ_j) < 2. For η ≥ 0 put g_η(x) = h(x + η).

- g_η ∈ P_n(I) for every η > 0: g_η is continuous on (−η, ∞) ⊇ I, and g_η(A) = h(A + ηI), with A + ηI positive definite and A + ηI ≤ B + ηI whenever A ≤ B have spectra in I.
- g_η ∉ M_n(I) for small η > 0: the admissibility of a depends only on Λ, and Σ_j a_j g_η(λ_j) = Σ_j a_j h(λ_j + η) tends to Σ_j a_j h(λ_j) < 0 as η → 0.

So P_n(I) \ M_n(I) ≠ ∅ for n ≥ 2 and M_n(I) \ P_{n+1}(I) ≠ ∅ for n ≥ 1. For n = 1 the gap is empty for continuous functions, exactly as on (0, ∞): with two points λ_1 < λ_2 the admissible a are c(−1, 1) with c ≥ 0, so a continuous function lies in M_1(I) if and only if it is increasing, that is, if and only if it lies in P_1(I).

**Lean.** lean-intervals/SparrIntervals.lean (one file, about 2,830 lines; parts 1 to 16 are copied from SparrClasses.lean) proves `Sparr.interval_gaps`: for every a > 0, both gaps on [0, a) and on (0, a). It uses only the standard axioms, and a clean build passed. The definitions in the file:

- **M_n(I):** Sparr's condition with the 2n points in I ∩ (0, ∞).
- **P_n(I):** h is continuous on I, and cfc h A ≤ cfc h B whenever A ≤ B are Hermitian n × n complex matrices with spectra in I (Mathlib's matrix order).

The proofs follow the argument above. For Theorem A it takes A = δ·diag(1, …, n + 1) and B = A + δJ with δ = a/(2(Σ_j j + n + 1)), and bounds the spectrum through the trace. For Theorem B it takes g_η(x) = h(x + η), uses cfc g_η(A) = cfc h(A + η) to get g_η ∈ P_n(I), scales the certificate points into (0, a), and takes η > 0 small by continuity.

## Lean

lean/SparrClasses.lean (one file, about 2,450 lines, Lean 4.36 with Mathlib) proves both theorems: `Sparr.M_not_P` (for every n ≥ 1 some h is in M_n but not in P_{n+1}) and `Sparr.P_not_M` (for every n ≥ 2 some h is in P_n but not in M_n). Both use only the standard axioms (propext, Classical.choice, Quot.sound), and a clean build passed. The file shares its general part with our Lean file for Ameur–Kaijser–Silvestrov Conjecture 3.4.

The definitions in the file:

- **k_t:** k_t(λ) = (tλ − 1)/(t + λ).
- **M_n:** Sparr's definition above, with 2n positive points (not required to be distinct), Σ a_j = 0, and the hypothesis Σ a_j k_t(λ_j) ≥ 0 for all t > 0.
- **P_n:** h is in P_n if cfc h B − cfc h A is positive semidefinite whenever A is a positive definite n × n complex matrix and B − A is positive semidefinite. Here cfc is Mathlib's continuous functional calculus. This is the definition of n-monotonicity on (0, ∞); the Löwner-matrix criterion is not used.

What is proved, not assumed:

- Membership in P_n: the derivative of t ↦ v*(h(A + t(B − A)))v is computed from resolvents through the spectral theorem and shown to be ≥ 0.
- Non-membership in P_{n+1}: A is diagonal and B = A + J (J the all-ones matrix). The quadratic form of the resolvent of B is computed exactly, and it is negative for the vector from partial fractions.
- Membership in M_n uses the polynomial reformulation (M) and the compactness lemma on polynomials ≥ 0 on (0, ∞), also proved in the file.

The Lean witnesses are special cases of the ones above:

- **Theorem A:** h = −Σ_{i=1}^n i/(i + λ) + (ε/2)/(1/2 + λ). Up to a constant, this is Σ c_i k_{t_i} − ε' k_s with t_i = i, s = 1/2.
- **Theorem B:** nodes 0, 4, 8, …, 4(n − 1) and c = 1. The weight is 1 at the node 4 and W at the other nodes, with −β at c, where β = 1/(2 L_1(1)² 4^{2n}) and L_1 is the Lagrange basis polynomial at 4. For h ∉ M_n the certificate is P(u) = L_1(u) r(u), where L_1 = u r. P vanishes at every node except 4, and it is taken at the 2n points λ_j = (j + 1)/(8n²), j = 0, …, 2n − 1. No limit of points is needed: D_Λ(1)/D_Λ(4) < 2·4^{−2n} because ∏(1 + λ_j) ≤ e^{1/2} < 2.

Not formalized: the remark that M_1 = P_1.

## Checks

check_gaps.py works in 120-digit arithmetic. For n = 2, 3, 4, 5 it builds the function of Theorem B (with b_i = i, w_i = 1, c = 0.3, δ = 0.1) and the certificate a for 2n points near 0. It checks:

- Σ a_j = 0;
- ⟨a, k_u⟩ ≥ 0 on a grid of u (up to rounding at about 10^-60);
- Σ a_j h(λ_j) < 0, matching the closed form;
- the minimum eigenvalue of 400 random Löwner matrices of order n is ≥ 0.

An LP test of Theorem A (random 2n-point sets, n = 2, 3) found no violation for small ε, and found negative eigenvalues on (n + 1)-point Löwner matrices.

## Earlier work

**Closest earlier result.** Osaka and Tomiyama (arXiv 0805.1996 v1, 2008, Proposition 2.3) state C_{2n} ⊊ P⁰_n for every n. Here C_{2n} is the Ameur–Kaijser–Silvestrov interpolation class (positive functions interpolated on every 2n points by a positive Pick function), and P⁰_n is the class of positive n-monotone functions. Positive members of C_{2n} lie in M_n, so their statement does not formally give Theorem B. Their proof would give it, if it were right, together with Sparr's lemma. We could not complete that proof: it asserts that no Pick function interpolates g_n = x + x³/3 + … + x^{2n−1}/(2n − 1) on a 2n-point set, but g_1 = x is itself a Pick function, and for n = 2, 3 a linear program found Pick interpolants on every random 2n-point set tested (numerical evidence only; see our companion write-up on Ameur–Kaijser–Silvestrov Conjecture 3.4, [result 167](../aks-interpolation-classes-proper-inclusions/writeup.md), which gives a complete proof of their statement). Theorem A has no earlier counterpart that we found.


Searched: GitHub issues, code and READMEs (arXiv ids, "Sparr", "matrix monotone"), indexes of AI-written preprints and results. On OpenAlex we listed the 17 works that cite the 2007 Math. Scand. paper. Of these we read four (arXiv 0805.1996, Ameur–Kaijser–Silvestrov J. Operator Theory 57 (2007) and Proc. Estonian Acad. Sci. 2006, Osaka's 2015 survey on gap problems); none treats the M_n gaps. Not read: Osaka–Tomiyama, "Note on the structure of the spaces of matrix monotone functions" (2011, Springer), and B. Simon, *Loewner's Theorem on Monotone Matrix Functions* (2019), Chapter 29 "Positive functions and Sparr's proof". Collections of AI-written results were also searched; no earlier answer was found.
