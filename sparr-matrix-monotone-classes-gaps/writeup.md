# Both gaps around Sparr's classes M\_n are nonempty

**AI-assisted proof (Claude)**

**In short.** In his 1980 proof of Löwner's theorem, G. Sparr (Math. Scand. 47 (1980) 266–274) introduced classes M\_n of functions on (0, ∞) with P\_{n+1} ⊆ M\_n ⊆ P\_n, where P\_n is the class of n-monotone (matrix monotone of order n) functions. Osaka, Silvestrov and Tomiyama write: "Proving that P\_n \ M\_n ≠ ∅ and M\_n \ P\_{n+1} ≠ ∅ for an arbitrary n is still an open problem" (arXiv math/0311072, 2003, Remark 3; repeated in arXiv math/0606421, Math. Scand. 100 (2007) 161–183). Sparr gave one function in P\_2 \ M\_2.

We prove:

- **Theorem A.** M\_n \ P\_{n+1} ≠ ∅ for every n ≥ 1.
- **Theorem B.** P\_n \ M\_n ≠ ∅ for every n ≥ 2. For n = 1 the gap is empty, because M\_1 = P\_1 (the monotone functions).

Both proofs use explicit rational functions. The 2007 paper also defines M\_n(I) for bounded intervals I = [0, a) (its Definition 5.1, with the points λ\_j taken in (0, a)), and lists the gap P\_n(I) \ M\_n(I) as open for bounded I too. Both theorems also hold for I = [0, a) and I = (0, a), for every a > 0 (Section "Bounded intervals"; also complete in Lean).

## Definitions

Put k\_t(λ) = (tλ − 1)/(t + λ) for t > 0, and k\_0(λ) = −1/λ. These are the extreme Pick functions on (0, ∞).

Sparr's class M\_n is the set of real h on (0, ∞) such that, for all λ\_1, …, λ\_{2n} > 0 and real a\_j with Σ a\_j = 0,

  Σ\_j a\_j k\_t(λ\_j) ≥ 0 for all t > 0  ⇒  Σ\_j a\_j h(λ\_j) ≥ 0.

P\_n is the class of n-monotone functions. For the C^1 functions used here, h ∈ P\_n if and only if every Löwner matrix [h[μ\_i, μ\_j]] of order n is positive semidefinite, where h[x, y] = (h(x) − h(y))/(x − y) and h[x, x] = h'(x).

For points Λ = {λ\_j} write D\_Λ(u) = ∏\_j (u + λ\_j)^{-1}.

## Two reformulations

Both reformulations are for h = Σ\_k c\_k k\_{t\_k}, a finite real combination with t\_k ≥ 0. Put c'\_k = c\_k (1 + t\_k²).

**(M) Sparr's condition.** Fix distinct λ\_1, …, λ\_m > 0 with m ≤ 2n. Vectors a with Σ a\_j = 0 correspond one-to-one to polynomials P of degree ≤ m − 2, through

  Σ\_j a\_j/(u + λ\_j) = −P(u) D\_Λ(u).

A direct computation gives ⟨a, k\_t⟩ = (1 + t²) P(t) D\_Λ(t) (also for t = 0). So a is admissible if and only if P ≥ 0 on [0, ∞). Hence

  h ∈ M\_n ⟺ Σ\_k c'\_k P(t\_k) D\_Λ(t\_k) ≥ 0 for every such Λ and every P ≥ 0 on [0, ∞) of degree ≤ m − 2.

**(P) Löwner matrices.** Since k\_t[x, y] = (1 + t²)/((t + x)(t + y)), the Löwner matrix of h on μ\_1, …, μ\_n is Σ\_k c'\_k v\_k v\_kᵀ with v\_k = ((t\_k + μ\_j)^{-1})\_j. Writing Σ\_j ξ\_j/(t + μ\_j) = q(t)/∏\_j(t + μ\_j), with q an arbitrary polynomial of degree ≤ n − 1, gives

  ξᵀ L ξ = Σ\_k c'\_k q(t\_k)² D\_μ(t\_k)²,  where D\_μ(t)² = ∏\_j (t + μ\_j)^{-2}.

So P\_n tests only squares q², at doubled points. M\_n tests every polynomial that is nonnegative on [0, ∞). Such a polynomial is q\_1(u)² + u q\_2(u)², at 2n arbitrary points. The proofs below exploit both differences.

We use one elementary fact repeatedly. For c ≠ s and λ > 0, the ratio (s + λ)/(c + λ) lies strictly between 1 and s/c.

## Theorem A: M\_n \ P\_{n+1} ≠ ∅

Let n ≥ 1. Fix distinct t\_1, …, t\_n > 0, weights c\_i > 0, and a point s > 0 different from all t\_i. Put

  h\_ε = Σ\_{i=1}^n c\_i k\_{t\_i} − ε k\_s.

**h\_ε ∉ P\_{n+1} for every ε > 0.** On any n + 1 points, the Löwner matrix is G − ε(1 + s²) v\_s v\_sᵀ, where G = Σ c\_i(1 + t\_i²) v\_{t\_i} v\_{t\_i}ᵀ has rank ≤ n. The n + 1 vectors v\_{t\_1}, …, v\_{t\_n}, v\_s are independent, because they form a Cauchy matrix with distinct nodes. So some y is orthogonal to every v\_{t\_i} but not to v\_s, and yᵀ L y = −ε(1 + s²)⟨y, v\_s⟩² < 0.

**h\_ε ∈ M\_n for small ε > 0.** By (M) we need

  ε(1 + s²) P(s) ≤ Σ\_i c\_i(1 + t\_i²) ρ\_i P(t\_i),  where ρ\_i = D\_Λ(t\_i)/D\_Λ(s) = ∏\_j (s + λ\_j)/(t\_i + λ\_j).

Each factor of ρ\_i is at least min(1, s/t\_i), so ρ\_i ≥ m\_i := min(1, s/t\_i)^{2n} > 0. It is therefore enough that ε(1 + s²) P(s) ≤ Σ\_i w\_i P(t\_i), with w\_i = c\_i(1 + t\_i²) m\_i, for every P ≥ 0 on [0, ∞) of degree ≤ 2n − 2.

Let C be the closed cone of such P, and φ(P) = P(s) + Σ P(t\_i). A nonzero P ∈ C cannot vanish at the n + 1 positive points s, t\_1, …, t\_n: each interior zero is double, which would need degree ≥ 2n + 2. So φ > 0 on C \ {0}, and {P ∈ C : φ(P) = 1} is compact. On this set, F(P) = Σ w\_i P(t\_i) is positive, again because P cannot vanish at all t\_i. So F has a minimum f\_0 > 0 there, and P(s) ≤ 1 ≤ F(P)/f\_0. Hence every ε ≤ f\_0/(1 + s²) works. ∎

(For n = 1 this is the elementary fact that c k\_t − ε k\_s is increasing for small ε, but not 2-monotone.)

## Theorem B: P\_n \ M\_n ≠ ∅ for n ≥ 2

Let n ≥ 2. Choose nodes 0 < b\_1 < … < b\_{n−1}, weights w\_i > 0, a number δ ∈ (0, 1) and a point c with 0 < c < (1 − δ) b\_1. Let ℓ\_i be the Lagrange basis on b\_1, …, b\_{n−1} (degree n − 2), L\_0 the Lagrange basis polynomial at the node 0 for the nodes {0, b\_1, …, b\_{n−1}}, and

  S = c² Σ\_i ℓ\_i(c)² (b\_i/c)^{2n} / (w\_i b\_i²),  β = (1 − δ)/S,  W ≥ L\_0(c)²/(δ S).

Define

  h = W k\_0 + Σ\_i (w\_i/(1 + b\_i²)) k\_{b\_i} − (β/(1 + c²)) k\_c,

so that the weights c'\_k are W at 0, w\_i at b\_i, and −β at c.

**h ∈ P\_n.** By (P), with N = n points μ, positivity of the form Σ c'\_k D(t\_k) q(t\_k)², where D = D\_μ², is equivalent (Lagrange interpolation on the n nodes 0, b\_1, …, b\_{n−1}) to

  β D(c) [ L\_0(c)²/(W D(0)) + Σ\_i L\_{b\_i}(c)²/(w\_i D(b\_i)) ] ≤ 1,  with L\_{b\_i}(c) = (c/b\_i) ℓ\_i(c).

Now D(c)/D(0) ≤ 1, and D(c)/D(b\_i) = ∏\_j ((b\_i + μ\_j)/(c + μ\_j))² < (b\_i/c)^{2n}. So the left side is at most β(L\_0(c)²/W + S) = (1 − δ)(L\_0(c)²/(W S) + 1) ≤ (1 − δ)(1 + δ) < 1.

**h ∉ M\_n.** Use (M) with P(u) = u r(u)², where deg r ≤ n − 2, so deg P ≤ 2n − 3 and P ≥ 0 on [0, ∞). The atom at 0 drops out, and

  Σ c'\_k P(t\_k) D\_Λ(t\_k) = Σ\_i w\_i b\_i r(b\_i)² D\_Λ(b\_i) − β c r(c)² D\_Λ(c).

Choose r(b\_i) = ℓ\_i(c)/(w\_i b\_i D\_Λ(b\_i)). Then r(c) = T := Σ\_i ℓ\_i(c)²/(w\_i b\_i D\_Λ(b\_i)), and the sum equals T(1 − β c D\_Λ(c) T). Let the 2n points of Λ tend to 0. Then D\_Λ(c)/D\_Λ(b\_i) → (b\_i/c)^{2n}, and

  β c D\_Λ(c) T → β c Σ\_i ℓ\_i(c)² (b\_i/c)^{2n}/(w\_i b\_i) ≥ β (b\_1/c) S = (1 − δ) b\_1/c > 1.

So for 2n distinct points close enough to 0 the sum is negative, and h ∉ M\_n. ∎

**Mechanism.** The positive atom at 0 (the function −1/λ) is seen by the squares q² tested in P\_n, but it is invisible to the polynomials u·r² that M\_n also tests. Theorem A instead uses the fact that M\_n tests only 2n points, while P\_{n+1} effectively tests 2n + 2.

## Bounded intervals

Let a > 0 and I = [0, a) or (0, a). M\_n(I) has the definition above with λ\_1, …, λ\_{2n} ∈ (0, a), and the test functions k\_t, t > 0, unchanged (Definition 5.1 and Remark 5.2 of the 2007 paper). P\_n(I) is the class of continuous f on I with f(A) ≤ f(B) whenever A ≤ B are Hermitian n × n matrices with spectra in I.

**Theorem A on I.** Take h\_ε from Theorem A, restricted to I. Its poles are at −t\_i and −s, so it is continuous on [0, a).

- h\_ε ∈ M\_n(I): the hypothesis of M\_n(I) is the hypothesis of M\_n((0, ∞)) for points that happen to lie in (0, a), and the conclusion is the same.
- h\_ε ∉ P\_{n+1}(I): take A = diag(μ\_1, …, μ\_{n+1}) with distinct μ\_j ∈ (0, a/2), and B = A + δJ, J the all-ones matrix, with 0 < δ < a/(2(n + 1)), so that the spectrum of B lies in (0, a). For τ ≥ 0 and real v, the Sherman–Morrison formula gives v\*(τ + B)^{-1} v = Σ\_j v\_j²/(τ + μ\_j) − δπ\_τ²/(1 + δσ\_τ), with π\_τ = Σ\_j v\_j/(τ + μ\_j) and σ\_τ = Σ\_j 1/(τ + μ\_j). Choose v by partial fractions so that π\_{t\_i} = 0 for every i and π\_s ≠ 0 (possible because n + 1 > n). Then v\*(h\_ε(B) − h\_ε(A))v = −ε(1 + s²) δ π\_s²/(1 + δσ\_s) < 0.

**Theorem B on I.** Let h be the function of Theorem B, and let Λ, a be a certificate for h ∉ M\_n((0, ∞)) with all points λ\_j in (0, a). Such a certificate exists for every a > 0: in the Lean version below the points can be scaled down by any factor θ ∈ (0, 1], because the proof only uses ∏\_j (1 + λ\_j) < 2. For η ≥ 0 put g\_η(x) = h(x + η).

- g\_η ∈ P\_n(I) for every η > 0: g\_η is continuous on (−η, ∞) ⊇ I, and g\_η(A) = h(A + ηI), with A + ηI positive definite and A + ηI ≤ B + ηI whenever A ≤ B have spectra in I.
- g\_η ∉ M\_n(I) for small η > 0: the admissibility of a depends only on Λ, and Σ\_j a\_j g\_η(λ\_j) = Σ\_j a\_j h(λ\_j + η) tends to Σ\_j a\_j h(λ\_j) < 0 as η → 0.

So P\_n(I) \ M\_n(I) ≠ ∅ for n ≥ 2 and M\_n(I) \ P\_{n+1}(I) ≠ ∅ for n ≥ 1. For n = 1 the gap is empty for continuous functions, exactly as on (0, ∞): with two points λ\_1 < λ\_2 the admissible a are c(−1, 1) with c ≥ 0, so a continuous function lies in M\_1(I) if and only if it is increasing, that is, if and only if it lies in P\_1(I).

**Lean.** lean-intervals/SparrIntervals.lean (one file, about 2,830 lines; parts 1 to 16 are copied from SparrClasses.lean) proves `Sparr.interval_gaps`: for every a > 0, both gaps on [0, a) and on (0, a). It uses only the standard axioms, and a clean build passed. The definitions in the file:

- **M\_n(I):** Sparr's condition with the 2n points in I ∩ (0, ∞).
- **P\_n(I):** h is continuous on I, and cfc h A ≤ cfc h B whenever A ≤ B are Hermitian n × n complex matrices with spectra in I (Mathlib's matrix order).

The proofs follow the argument above. For Theorem A it takes A = δ·diag(1, …, n + 1) and B = A + δJ with δ = a/(2(Σ\_j j + n + 1)), and bounds the spectrum through the trace. For Theorem B it takes g\_η(x) = h(x + η), uses cfc g\_η(A) = cfc h(A + η) to get g\_η ∈ P\_n(I), scales the certificate points into (0, a), and takes η > 0 small by continuity.

## Lean

lean/SparrClasses.lean (one file, about 2,450 lines, Lean 4.36 with Mathlib) proves both theorems: `Sparr.M_not_P` (for every n ≥ 1 some h is in M\_n but not in P\_{n+1}) and `Sparr.P_not_M` (for every n ≥ 2 some h is in P\_n but not in M\_n). Both use only the standard axioms (propext, Classical.choice, Quot.sound), and a clean build passed. The file shares its general part with our Lean file for Ameur–Kaijser–Silvestrov Conjecture 3.4.

The definitions in the file:

- **k\_t:** k\_t(λ) = (tλ − 1)/(t + λ).
- **M\_n:** Sparr's definition above, with 2n positive points (not required to be distinct), Σ a\_j = 0, and the hypothesis Σ a\_j k\_t(λ\_j) ≥ 0 for all t > 0.
- **P\_n:** h is in P\_n if cfc h B − cfc h A is positive semidefinite whenever A is a positive definite n × n complex matrix and B − A is positive semidefinite. Here cfc is Mathlib's continuous functional calculus. This is the definition of n-monotonicity on (0, ∞); the Löwner-matrix criterion is not used.

What is proved, not assumed:

- Membership in P\_n: the derivative of t ↦ v\*(h(A + t(B − A)))v is computed from resolvents through the spectral theorem and shown to be ≥ 0.
- Non-membership in P\_{n+1}: A is diagonal and B = A + J (J the all-ones matrix). The quadratic form of the resolvent of B is computed exactly, and it is negative for the vector from partial fractions.
- Membership in M\_n uses the polynomial reformulation (M) and the compactness lemma on polynomials ≥ 0 on (0, ∞), also proved in the file.

The Lean witnesses are special cases of the ones above:

- **Theorem A:** h = −Σ\_{i=1}^n i/(i + λ) + (ε/2)/(1/2 + λ). Up to a constant, this is Σ c\_i k\_{t\_i} − ε' k\_s with t\_i = i, s = 1/2.
- **Theorem B:** nodes 0, 4, 8, …, 4(n − 1) and c = 1. The weight is 1 at the node 4 and W at the other nodes, with −β at c, where β = 1/(2 L\_1(1)² 4^{2n}) and L\_1 is the Lagrange basis polynomial at 4. For h ∉ M\_n the certificate is P(u) = L\_1(u) r(u), where L\_1 = u r. P vanishes at every node except 4, and it is taken at the 2n points λ\_j = (j + 1)/(8n²), j = 0, …, 2n − 1. No limit of points is needed: D\_Λ(1)/D\_Λ(4) < 2·4^{−2n} because ∏(1 + λ\_j) ≤ e^{1/2} < 2.

Not formalized: the remark that M\_1 = P\_1.

## Checks

check\_gaps.py works in 120-digit arithmetic. For n = 2, 3, 4, 5 it builds the function of Theorem B (with b\_i = i, w\_i = 1, c = 0.3, δ = 0.1) and the certificate a for 2n points near 0. It checks:

- Σ a\_j = 0;
- ⟨a, k\_u⟩ ≥ 0 on a grid of u (up to rounding at about 10^-60);
- Σ a\_j h(λ\_j) < 0, matching the closed form;
- the minimum eigenvalue of 400 random Löwner matrices of order n is ≥ 0.

An LP test of Theorem A (random 2n-point sets, n = 2, 3) found no violation for small ε, and found negative eigenvalues on (n + 1)-point Löwner matrices.

## Earlier work

**Closest earlier result.** Osaka and Tomiyama (arXiv 0805.1996 v1, 2008, Proposition 2.3) state C\_{2n} ⊊ P⁰\_n for every n. Here C\_{2n} is the Ameur–Kaijser–Silvestrov interpolation class (positive functions interpolated on every 2n points by a positive Pick function), and P⁰\_n is the class of positive n-monotone functions. Positive members of C\_{2n} lie in M\_n, so their statement does not formally give Theorem B. Their proof would give it, if it were right, together with Sparr's lemma. We could not complete that proof: it asserts that no Pick function interpolates g\_n = x + x³/3 + … + x^{2n−1}/(2n − 1) on a 2n-point set, but g\_1 = x is itself a Pick function, and for n = 2, 3 a linear program found Pick interpolants on every random 2n-point set tested (numerical evidence only; see our companion write-up on Ameur–Kaijser–Silvestrov Conjecture 3.4, [result 167](../aks-interpolation-classes-proper-inclusions/writeup.md), which gives a complete proof of their statement). Theorem A has no earlier counterpart that we found.


Searched: GitHub issues, code and READMEs (arXiv ids, "Sparr", "matrix monotone"), indexes of AI-written preprints and results. On OpenAlex we listed the 17 works that cite the 2007 Math. Scand. paper. Of these we read four (arXiv 0805.1996, Ameur–Kaijser–Silvestrov J. Operator Theory 57 (2007) and Proc. Estonian Acad. Sci. 2006, Osaka's 2015 survey on gap problems); none treats the M\_n gaps. Not read: Osaka–Tomiyama, "Note on the structure of the spaces of matrix monotone functions" (2011, Springer), and B. Simon, *Loewner's Theorem on Monotone Matrix Functions* (2019), Chapter 29 "Positive functions and Sparr's proof". Collections of AI-written results were also searched; no earlier answer was found.
