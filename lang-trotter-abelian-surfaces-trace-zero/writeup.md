# The trace-zero local factors in the Lang–Trotter conjecture for abelian varieties

**AI-assisted proof (Claude)**

Status: proved by hand, with computer checks. Lean: not complete. The level-one counts, the quadric recursion, the limit and the singular-set algebra are checked in Lean; the lifting step (Section 3 apart from the quadric count), Theorems 2 and 3 and Sections 4 and 5 are proved by hand only (see "Lean" below).

## The question

Cojocaru, Davis, Silverberg and Stange, *Arithmetic properties of the Frobenius traces defined by a rational abelian variety* (IMRN 2017, [arXiv:1504.00902](https://arxiv.org/abs/1504.00902)), state a Lang–Trotter conjecture (their Conjecture 4, formula (39)) for a principally polarized abelian g-fold A/Q with open adelic image, for traces t ≠ 0. Its constant involves

F\_t(m) = m · |C(m,t)| / |G(m)|,  C(m,t) = {M ∈ G(m) : tr M ≡ t mod m},

where G(m) is the image of Galois in GSp\_2g(Z/mZ), and the limit of F\_t(m) as m runs through the integers ordered by divisibility. For t ≠ 0 they prove that the limit exists and is an infinite product (their Lemma 12 (iii), (iv)). For t = 0 they write (Section 5, after (39)):

> "When t = 0 and g ≥ 2, we are currently unable to make a similar statement and relegate such a study to future work."

The later papers that cite them still state the conjecture only for t ≠ 0 when g ≥ 2 (for example Cojocaru–Wang, arXiv 2207.02913, Math. Z. 2026, formula (2)).

In short: for abelian surfaces (g = 2) we compute the trace-zero local factors exactly, and for every g ≥ 2 we show that the trace-zero limit exists (Corollary 2), which is the statement the authors left open. This does not prove the Lang–Trotter conjecture itself; it only makes its trace-zero constant well defined. Exact values are given for g = 2 only, and the limit may be 0.

The difficulty is that for t = 0 every prime ℓ divides t, so at every prime one needs the ℓ-adic limit of F\_0(ℓ^n), not just the value at n = 1, together with enough uniformity for the product to converge.

## Results

Write G\_n = GSp\_4(Z/ℓ^n) and

F(ℓ^n) = ℓ^n · #{M ∈ G\_n : tr M ≡ 0 mod ℓ^n} / |G\_n|.

**Theorem 1 (g = 2, every odd prime ℓ).**

- F(ℓ) = ℓ²(ℓ⁴ − ℓ − 1) / ((ℓ−1)²(ℓ+1)²(ℓ²+1)).
- For n ≥ 2, F(ℓ^n) = F(ℓ) + (ℓ² E(n−2) − ℓ) / ((ℓ²−1)(ℓ⁴−1)), where E(0) = 1, E(1) = 1 + ℓ⁻² − ℓ⁻³ and E(m) = 1 + ℓ⁻² − ℓ⁻³ − ℓ⁻⁵ + ℓ⁻⁴ E(m−2).
- So F(ℓ^n) never becomes constant in n (E(m) moves strictly towards its limit), but it converges:

  lim F(ℓ^n) = ℓ²(ℓ⁵ + ℓ⁴ − ℓ² − ℓ − 1) / ((ℓ−1)²(ℓ+1)³(ℓ²+1)).

  For example 2799/2560 at ℓ = 3 and 92975/89856 at ℓ = 5.
- |F(ℓ^n) − 1| ≤ C/ℓ² for all n, with C absolute.

**Corollary (g = 2, t = 0).** Let A/Q be a principally polarized abelian surface with open adelic image. Then F\_0(m) has a limit as m runs through the positive integers ordered by divisibility, and

lim F\_0(m) = c\_A · ∏\_{ℓ ∤ 2m\_A} lim\_n F(ℓ^n),

where c\_A, the limit of the factor at the primes dividing 2m\_A, exists by Section 4 (its value depends on A and is not computed here; it could be 0, so positivity is not claimed). The proof: by CRT and the authors' Lemma 12 (ii), F\_0(m) = F\_0(m₁) ∏\_{ℓ^n ∥ m₂} F(ℓ^n) with m₁ | (2m\_A)^∞ and (m₂, 2m\_A) = 1. The uniform bound |F(ℓ^n) − 1| ≤ C/ℓ² of Theorem 1 is what lets the infinite product converge absolutely and uniformly in the exponents, so the limit along divisibility exists and splits as stated.

**Theorem 2 (odd g).** For odd g and every odd prime ℓ > g (ℓ ∤ m\_A), F(ℓ^n) = F(ℓ) for all n ≥ 1: the factor stabilises at the first level, as for elliptic curves. So for odd g the trace-zero constant is an infinite product of the level-one factors that the authors already bounded (their (9) gives 1 + O(ℓ⁻²)).

Now let g ≥ 2 be arbitrary and write F(ℓ^n) = ℓ^n·#{M ∈ GSp\_2g(Z/ℓ^n) : tr M ≡ 0}/|GSp\_2g(Z/ℓ^n)|.

**Theorem 3 (every g ≥ 2).**

- (a) For every prime ℓ (ℓ = 2 included), every compact open subgroup H ⊂ GSp\_2g(Z\_ℓ) and every x ∈ GSp\_2g(Z\_ℓ), the sequence ℓ^n·μ\_H{h ∈ H : tr(xh) ∈ ℓ^n Z\_ℓ} converges as n → ∞ (μ\_H the normalized Haar measure). In particular lim\_n F(ℓ^n) exists.
- (b) For every odd prime ℓ > g and all n ≥ 1, |F(ℓ^n) − F(ℓ)| ≤ C\_g·ℓ^{2−g−g²}, with C\_g depending only on g. (For odd g the difference is 0 by Theorem 2.)

**Corollary 2 (every g ≥ 2, t = 0).** Let A/Q be a principally polarized abelian g-fold with open adelic image. Then F\_0(m) has a limit as m runs through the positive integers ordered by divisibility, and

lim F\_0(m) = c\_A · ∏\_{ℓ ∤ 2m\_A, ℓ > g} lim\_n F(ℓ^n),

where c\_A, the limit of the part at ℓ = 2, at the primes dividing m\_A and at the primes ℓ ≤ g, exists by Theorem 3 (a). Its value is not computed and it could be 0. The product converges absolutely, with lim\_n F(ℓ^n) = 1 + O\_g(ℓ⁻²).

Proof of Corollary 2. By Lemma 12 (ii) of the paper, F\_0(m) = F\_0(m₁)·∏\_{ℓ^n ∥ m₂} F(ℓ^n), where m₁ is the part of m supported on 2, on the primes dividing m\_A and on the primes ≤ g. For the finitely many primes in m₁ the image is a compact open subgroup of ∏ GSp\_2g(Z\_ℓ). As in step 1 of Section 4, F\_0(m₁) is then a finite average of products of sequences of the form in Theorem 3 (a), so it converges along divisibility. For ℓ in m₂, the paper's (9) gives F(ℓ) = 1 + O(ℓ⁻²) for t = 0 and every g ≥ 2. Quoted from the TeX source: "Consequently, (9) holds for t = 0, g ≥ 2", where (9) is ℓ|C(ℓ,t)|/|GSp\_2g(Z/ℓZ)| = 1 + O(1/ℓ²), proved there from Kim's formula. With Theorem 3 (b), |F(ℓ^n) − 1| ≤ C/ℓ² uniformly in n, because 2 − g − g² ≤ −4. So the product converges uniformly in the exponents, and the limit exists and splits as stated. ∎

For g = 2 this is the Corollary above, with exact factors. For g ≥ 3 only existence is proved: computing the exact factors for even g ≥ 4 would need the level-one count N₀ for GSp\_2g and the discriminant class of the quadric in Section 5, which is not attempted.

## Proofs

Throughout ℓ is odd, J = [[0, I],[−I, 0]], and gsp\_2g = sp\_2g + scalars.

### 1. Where the trace map is singular

For M ∈ GSp\_2g over a field of characteristic ≠ 2, the differential of tr on the tangent space M·gsp\_2g is X ↦ tr(MX). It vanishes on sp\_2g = {J⁻¹S : S symmetric} exactly when MJ is antisymmetric, and on scalars when tr M = 0. If MJ is antisymmetric and MᵀJM = μJ, then M² = μI (expand MᵀJM with Jᵀ = −J). Conversely M² = μI gives MᵀJ = JM, so JM, and hence MJ, is antisymmetric.

If M² = μI with eigenvalues ±a (a² = μ), the two eigenspaces V₊, V₋ are ω-orthogonal (ω(ax, −ay) = μω(x,y) forces ω(x,y) = 0), so both are symplectic, of dimensions 2k and 2(g−k), and tr M = 2a(2k − g). Hence:

- For odd g and ℓ > g, no point of GSp\_2g(F\_ℓ) with trace 0 is singular. Every trace-zero point lifts with exactly ℓ^{dim−1} preimages at each level (Hensel on the linear equations defining the fibres of G\_{n+1} → G\_n). This gives Theorem 2.
- For g = 2 the singular trace-zero points are S = {M : M² = μ(M) I, tr M = 0}, eigenvalues a, a, −a, −a.

### 2. Counting at level one (g = 2)

**|S(F\_ℓ)| = (ℓ−1)ℓ⁴.** For fixed multiplier μ the set is one Sp\_4(F\_ℓ)-orbit. If μ is a square, the stabiliser is SL\_2 × SL\_2 and the orbit has ℓ²(ℓ²+1) elements. If μ is not a square, the eigenspaces are defined over F\_ℓ², the stabiliser is SL\_2(F\_ℓ²) and the orbit has ℓ²(ℓ²−1) elements. Summing over μ gives (ℓ−1)ℓ⁴.

**N₀ = #{M ∈ GSp\_4(F\_ℓ) : tr M = 0} = |G₁|/ℓ + (ℓ−1)ℓ³(ℓ⁴ − ℓ³ − 1).** Write M = [[A, B],[C, D]]·diag(1,1,μ,μ) with the first factor in Sp\_4.

- The first two columns (A over C) form a Lagrangian frame. There are |Sp\_4|/ℓ³ frames.
- The completions of a frame are (B₀ + AS, D₀ + CS) with S symmetric (ℓ³ of them), and tr M = tr A + μ(tr D₀ + tr CS).
- If C is not antisymmetric, the trace is a non-constant affine function of S, so ℓ² completions have trace 0.
- If C = 0, then A is invertible, D₀ = A⁻ᵀ, and the condition is tr A·(1 + μ/det A) = 0.
- If C = cJ₂ with c ≠ 0, then A is traceless, D₀ = 0 is a completion, and all ℓ³ completions have trace 0.

Adding up gives the formula. (It agrees with the authors' citation of Kim, and with direct counts for ℓ = 3, 5, 7, 11, 13: `scripts/n0.c`, `scripts/sp4.c`.)

This gives F(ℓ) = ℓN₀/|G₁|, the first line of Theorem 1.

### 3. Lifting

Let K₁ be the kernel of GSp\_4(Z\_ℓ) → GSp\_4(F\_ℓ) and let M̄ ∈ G₁ have trace 0.

- **Smooth M̄ (M̄ ∉ S).** The linear form X ↦ tr(M̄X) on gsp\_4(F\_ℓ) is nonzero. So in the Cayley chart M̄-coset = M₁·C(ℓY) (C(Z) = (1+Z)(1−Z)⁻¹, which is a measure-preserving bijection ℓ·gsp\_4(Z\_ℓ) → K₁ for odd ℓ), Hensel's lemma gives conditional density exactly ℓ^{−(n−1)} of having tr ≡ 0 mod ℓ^n.
- **Singular M̄ ∈ S.** Lift M̄ to M₀ ∈ S(Z\_ℓ). Conjugating, M₀ is one of two models: diag(1,−1,1,−1)·a (split), or diag(N, μN⁻ᵀ) with N = [[0, μ],[1, 0]] (μ not a square).
  - Let θ = conjugation by M₀ and gsp\_4 = l ⊕ p its ±1 eigenspaces. Here l is the Lie algebra of the centraliser L of M₀: similitudes of V₊ and V₋ with equal multiplier, dimension 7. The space p (the off-diagonal blocks) has dimension 4.
  - The map Ψ(X, h) = e^X (M₀h) e^{−X}, from ℓp(Z\_ℓ) × K₁(L) to M₀K₁, equals M₀ e^{−X} h e^{−X}. In coordinates X = ℓX', h = C(ℓH') it has the form (X', H') ↦ H' − 2X' + ℓ·(power series with Z\_ℓ coefficients). For odd ℓ it is therefore a measure-preserving bijection (a linear isomorphism mod ℓ plus ℓ times an integral series is a bijection at every level ℓ^k).
  - Since tr is conjugation invariant, tr Ψ(X, h) = tr(M₀h).
  - In the split case h = λ(h₁, h₂) with h\_i = C(ℓY\_i), Y\_i ∈ sl\_2(Z\_ℓ), and tr C(ℓY) = 2 + 4ℓ²δ/(1 − ℓ²δ) with δ = −det Y = x² + yz. So tr(M₀h) = 4aλℓ²(δ₁ − δ₂)/((1−ℓ²δ₁)(1−ℓ²δ₂)), and tr ≡ 0 mod ℓ^n exactly when δ₁ ≡ δ₂ mod ℓ^{n−2}.
  - In the non-split case the condition is Tr\_{F\_ℓ²/F\_ℓ}(√μ·δ/(1−ℓ²δ)) ∈ ℓ^{n−2}Z\_ℓ, with δ the same form over the unramified quadratic extension.
  - In both cases the condition reads Q(u) + ℓ²R(u) ≡ 0 mod ℓ^{n−2}. Here u ∈ Z\_ℓ⁶ is Haar distributed, R is an integral series of order ≥ 3, and Q is a nondegenerate split (hyperbolic) form of rank 6: q ⊥ (−q) in the split case, Tr(√μ·q) = H³ in the other case.
- **Lemma (perturbed quadric).** For such Q + ℓ²R, the probability D(m) of lying in ℓ^m Z\_ℓ depends only on Q:
  - Nonzero isotropic residues lift with density ℓ^{−(m−1)} (Hensel, ∇Q ≠ 0 mod ℓ).
  - The zero residue rescales to the same shape.
  - So D(m) = (ℓ⁵ + ℓ³ − ℓ² − 1)ℓ^{−5−m} + ℓ⁻⁶ D(m−2), with D(0) = 1 and D(1) = (ℓ⁵ + ℓ³ − ℓ²)/ℓ⁶ (ℓ⁵ + ℓ³ − ℓ² is the number of zeros of H³ over F\_ℓ). E(m) = ℓ^m D(m) is the E of Theorem 1.

Putting these together:

F(ℓ^n) = ℓ(N₀ − |S|)/|G₁| + ℓ²|S| E(n−2)/|G₁|,

which is Theorem 1 after simplification (sympy). Since |S|/|G₁| = 1/((ℓ²−1)(ℓ⁴−1)) and E is bounded, the uniform bound follows, together with the authors' (9) for F(ℓ).

### 4. Primes dividing 2m\_A (ℓ = 2 included)

This uses only standard ℓ-adic analysis over Q\_ℓ (inverse function theorem, analytic Morse lemma, local densities of quadratic forms), not the integral slice of Section 3, so it works at ℓ = 2.

1. The image on the (2m\_A)-part is a compact open subgroup H of ∏\_{ℓ | 2m\_A} GSp\_4(Z\_ℓ), so it contains a product K = ∏ K\_r(ℓ) of principal congruence subgroups and is a finite union of cosets xK. The condition tr ≡ 0 mod ∏ ℓ^{n\_ℓ} is a separate condition at each prime, and K is a product, so F\_0(m₁) is a finite average of products over ℓ of ℓ^{n}·μ\_{K\_r(ℓ)}{k : tr(x\_ℓ k) ∈ ℓ^n Z\_ℓ}. It is enough to show that each such sequence converges as n → ∞.
2. Fix ℓ and the coset x\_ℓK\_r, and let f(k) = tr(x\_ℓ k), an analytic function on a compact 11-dimensional ℓ-adic manifold. Partition the coset into finitely many small balls. On a ball where f has no zero, |f| is bounded below, so the ball contributes 0 for large n.
3. **Smooth zeros.** Near a zero where the differential of f is nonzero, shrink the ball so that |∇f| is constant on it. Hensel's lemma then gives fibre volume exactly proportional to ℓ^{−n} for large n, so the contribution is eventually constant.
4. **Singular zeros.** By Section 1 (valid over any field of characteristic 0, so over Q\_2), the singular zeros are the points of S: M₀² = μI, eigenvalues a, a, −a, −a. Near M₀ ∈ S(Q\_ℓ), the map Ψ(X, h) = e^X M₀h e^{−X} (X ∈ p, h ∈ L̃ = centraliser of M₀, dimensions 4 + 7 = 11) has differential (X, H) ↦ M₀(H − 2X) at (0, 1). Since 2 is invertible in Q\_ℓ, Ψ is a local analytic isomorphism by the ℓ-adic inverse function theorem. Also tr∘Ψ(X, h) = tr(M₀h) = λ·φ₀(h₀) near 1, with λ the scalar part. Here φ₀ is a function on the 6-dimensional derived group with a critical point at 1 and nondegenerate Hessian: q ⊥ (−q) if the eigenvalues are in Q\_ℓ, Tr(a·q) if not, where q is the trace form on sl\_2.
5. By the analytic Morse lemma over Q\_ℓ (characteristic 0), φ₀ = Q(y) in suitable analytic coordinates y ∈ Q\_ℓ⁶ on a small ball, with Q nondegenerate. Haar measure in these coordinates has an analytic, nonvanishing density, which is constant in absolute value on small enough balls, and λ has constant valuation there. So on such a ball the contribution is a constant times ℓ^{n}·P(Q(ℓ^a w) ∈ ℓ^{n−c} Z\_ℓ) for w uniform in Z\_ℓ⁶.
6. **Densities of Q.** For w primitive, |∇Q(w)| = |2Aw| is bounded below (Q nondegenerate), so the primitive part stabilises by Hensel. The imprimitive part rescales w = ℓw', Q ↦ ℓ²Q, with relative weight ℓ^{−6}. So ℓ^m P(Q(w) ∈ ℓ^m Z\_ℓ) = (eventually constant) + ℓ^{−4}·ℓ^{m−2}P(Q(w') ∈ ℓ^{m−2} Z\_ℓ) converges, because the rank 6 is ≥ 3.
7. S ∩ (zero set of f) is compact, so finitely many balls suffice. A finite sum of convergent sequences converges. ∎

The limit at these primes is not computed and could be 0 for some A.

### 5. Every g (Theorem 3)

**Singular points.** Section 1 holds for every g. Over a field of characteristic 0, or of characteristic ℓ > g, a singular trace-zero point has M² = μI and tr M = 2a(2k − g) = 0, so 2k = g (in characteristic ℓ we have |2k − g| ≤ g < ℓ). So there are none for odd g. For even g, S consists of the M with M² = μI whose eigenspaces V₊, V₋ both have dimension g. (In the non-split case V₋ is the conjugate of V₊, so both have dimension g automatically. For odd g this is impossible, because a symplectic space has even dimension.)

**Local model at M₀ ∈ S (even g).**
- θ = conjugation by M₀ splits gsp\_2g = l ⊕ p, with l the Lie algebra of the centraliser L̃ = {(h₊, h₋) ∈ GSp(V₊) × GSp(V₋) with equal multipliers} (dimension g(g+1) + 1), and dim p = g².
- As in Sections 3 and 4, Ψ(X, h) = e^X (M₀h) e^{−X} = M₀e^{−X}he^{−X} has differential (X, H) ↦ M₀(H − 2X), and tr Ψ(X, h) = tr(M₀h).
- Write h = λ(s₊, s₋) with s± ∈ Sp(V±) and λ scalar. Then tr(M₀h) = aλ(tr s₊ − tr s₋).
- On sp(V) (dim V = g), tr Y^j = 0 for odd j, since odd powers of a Hamiltonian matrix are Hamiltonian. So tr e^Y = g + ½ tr Y² + (terms of degree ≥ 4) and tr C(ℓY) = g + 2Σ\_{j≥1} ℓ^{2j} tr Y^{2j} = g + 2ℓ² tr Y² + O(ℓ⁴).
- The Hessian of tr s₊ − tr s₋ at 1 is B(Y₊) − B(Y₋) with B(Y) = tr Y² (split case), or Tr\_{K'/K}(a·B(Y₊)) (non-split case, K' = K(a), s₋ the conjugate of s₊).

**B is nondegenerate in every characteristic ≠ 2.** Write Y = JS with S symmetric (Lean: LT.sp\_iff). If tr(JS·JS') = 0 for all symmetric S', then JSJ is antisymmetric (Lean: LT.trace\_sym\_iff, 2 invertible). But (JSJ)ᵀ = JᵀSJᵀ = JSJ is symmetric. So JSJ = 0 and S = 0. Hence the quadratic form at a singular point is nondegenerate of rank r = 2·dim sp\_g = g(g+1) ≥ 6. This holds over Q\_ℓ and over F\_ℓ for odd ℓ, in both the split and the non-split case. (For the non-split case, Tr\_{F\_ℓ²/F\_ℓ}(a·B) is nondegenerate because B is nondegenerate over F\_ℓ², a ≠ 0, and the trace form of F\_ℓ²/F\_ℓ is nondegenerate.)

**Proof of (a).** Section 4 word for word, with rank 6 replaced by r = g(g+1) ≥ 6:
- finitely many small balls;
- smooth zeros are exact by Hensel;
- at a singular zero M₀ ∈ S(Q\_ℓ), Ψ is a local analytic isomorphism and tr = aλφ₀, where φ₀ = Q(y) after the analytic Morse lemma, with Q nondegenerate of rank r;
- the density recursion ℓ^m P(Q ∈ ℓ^m) = (eventually constant) + ℓ^{2−r}·ℓ^{m−2}P(Q ∈ ℓ^{m−2}) converges since r ≥ 3.

For odd g no singular zeros occur at all, and each sequence is eventually constant.

**Proof of (b)** (odd ℓ > g, G(ℓ^n) = GSp\_2g(Z/ℓ^n)). Split Haar measure by the residue M̄ ∈ G₁ = GSp\_2g(F\_ℓ).
- *Smooth residues* (tr M̄ = 0 and the form X ↦ tr(M̄X) is nonzero on gsp(F\_ℓ)). As in Section 3, the conditional probability of tr ≡ 0 mod ℓ^n is exactly ℓ^{−(n−1)}. These residues contribute the same amount to F(ℓ^n) as to F(ℓ).
- *Singular residues.* By Section 1 over F\_ℓ (sq\_of\_anti with μ a unit), M̄² = μ̄I. M̄ is semisimple because x² − μ̄ is separable, and tr M̄ = 2a(2k − g) ≡ 0 forces 2k = g since ℓ > g. So M̄ ∈ S(F\_ℓ) (even g only). Lift M̄ to M₀ ∈ S(Z\_ℓ): lift a by Hensel and lift symplectic bases of V± (over the unramified quadratic extension in the non-split case). The integral slice of Section 3 works verbatim, since it uses only gsp = l ⊕ p and 2 ∈ Z\_ℓ^×. In it,
  tr = aλ(tr C(ℓY₊) − tr C(ℓY₋)) = 2aλℓ²(Q(u) + ℓ²R(u)),
  with 2aλ a unit, u Haar-distributed in Z\_ℓ^r (over the unramified extension, via Tr, in the non-split case), Q nondegenerate mod ℓ of rank r, and R integral of order ≥ 3. So the conditional probability is D(n−2) = P(Q + ℓ²R ∈ ℓ^{n−2}Z\_ℓ) for n ≥ 2.
- *Lemma (uniform bound).* If Q is nondegenerate mod ℓ of rank r ≥ 6, ℓ ≥ 3 and R is integral of order ≥ 3, then ℓ^m D(m) ≤ 3 for all m ≥ 0.
  Proof. Induction on m; m ≤ 1 is clear (D ≤ 1, and ℓD(1) ≤ ℓ(ℓ^{r−1} + ℓ^{r/2})/ℓ^r ≤ 2).
  - Primitive u with Q(u) ≡ 0 mod ℓ: there are at most ℓ^{r−1} + ℓ^{r/2} ≤ 2ℓ^{r−1} residues (a nondegenerate quadric in r variables over F\_ℓ). Each lifts with conditional density exactly ℓ^{−(m−1)} (Hensel, since ∇Q(u) ≢ 0). Together they give at most 2ℓ^{−m}.
  - u ≡ 0 (probability ℓ^{−r}): Q(ℓw) + ℓ²R(ℓw) = ℓ²(Q(w) + ℓ³R₁(w)), which is the same shape, so this part contributes ℓ^{−r}D'(m−2).
  - Hence ℓ^m D(m) ≤ 2 + ℓ^{2−r}·ℓ^{m−2}D'(m−2) ≤ 2 + 3ℓ^{−4} ≤ 3. ∎
  The bound does not depend on ℓ, on n, or on which model (split or non-split) M₀ has.
- *Conclusion.* F(ℓ^n) − F(ℓ) = (|S(F\_ℓ)|/|G₁|)·(ℓ^n D(n−2) − ℓ), and 0 ≤ ℓ^n D(n−2) ≤ 3ℓ². So |F(ℓ^n) − F(ℓ)| ≤ 3ℓ²|S(F\_ℓ)|/|G₁|.
- *Size of S.* For each of the ℓ − 1 multipliers μ, S\_μ over F̄\_ℓ is a single Sp\_2g-orbit (Witt's theorem), with connected stabiliser Sp\_g × Sp\_g. By Lang's theorem S\_μ(F\_ℓ) is a single Sp\_2g(F\_ℓ)-orbit, and its stabiliser H\_μ is an F\_ℓ-form of Sp\_g × Sp\_g (Sp\_g(F\_ℓ)² or Sp\_g(F\_ℓ²)), of dimension g(g+1). Using (ℓ−1)^d ≤ |H(F\_ℓ)| ≤ (ℓ+1)^d for a connected reductive group of dimension d:
  |S(F\_ℓ)| ≤ (ℓ−1)·(ℓ+1)^{2g²+g}/(ℓ−1)^{g²+g} ≤ c\_g ℓ^{g²+1},
  and |G₁| ≥ (ℓ−1)^{2g²+g+1}. So |F(ℓ^n) − F(ℓ)| ≤ C\_g ℓ^{2+g²+1−(2g²+g+1)} = C\_g ℓ^{2−g−g²}. ∎

For g = 2 this reproduces Sections 2–3: r = 6, |S| = (ℓ−1)ℓ⁴ and |G₁| ≍ ℓ¹¹, so the difference is O(ℓ⁻⁴).

## Checks (computed, not proved by computer)

- `scripts/sp4.c`: builds Sp\_4(F\_ℓ) by search (ℓ = 3, 5). It counts trace-zero elements of GSp\_4 and the set S, and confirms that the singular points are exactly S (no mismatch): N₀ = 37422 and 7737500, |S| = 162 and 2500.
- `scripts/n0.c`: the frame count for ℓ = 3, 5, 7, 11, 13. It agrees with the formula for N₀.
- `scripts/loc.c`: the conditional density at the split and the non-split singular points.
  - Exact over all Y mod 3 for ℓ = 3, n = 3: 21141/59049 = D(1) in both cases.
  - Sampled with 2·10⁷ points: ℓ = 3, n = 4 gives 0.12027 and 0.12022 (D(2) = 0.120256); ℓ = 3, n = 5 gives 0.040103 (D(3) = 0.040119); ℓ = 5, n = 4 gives 0.041361 (D(2) = 0.041331).
- `scripts/mc.c`: a Monte Carlo over products of random Levi and unipotent elements of GSp\_4(Z/27), 2·10⁷ samples. It gives F(27) ≈ 1.0948 ± 0.0012; Theorem 1 predicts 1.0932, and the level-one value is 1.0828.

## Lean

The folder `lean/` is a Lake project (Lean 4.36.0, Mathlib v4.36.0; `lake exe cache get`, then `lake build`; a fresh build takes about 1.5 minutes). Check.lean prints the axioms of the headline theorems; all depend only on propext, Classical.choice and Quot.sound. There is no sorry and no native\_decide. The files for this result are `LT/TZ1.lean` to `LT/TZ9.lean` and `LT/TZMain.lean` (about 1,600 lines); the other files in LT/ are the finite Gekeler counts they reuse.

Proved in Lean, from the definitions:

- **Level one, from the matrix definition.** GSp₄(F) = {M : MᵀΩM = μΩ for some μ ≠ 0} for any finite field F with q elements.
  - `TZ.card_GSp4`: |GSp₄(F)| = q⁴(q−1)(q²−1)(q⁴−1).
  - `TZ.card_trace_zero`: N₀ = #{M : tr M = 0} = q³(q−1)(q²−1)(q⁴−1) + (q−1)q³(q⁴−q³−1), which is |G|/q + (q−1)q³(q⁴−q³−1). This holds in every characteristic, 2 included.
  - `TZ.card_Sset`: in odd characteristic, the singular set S = {M : M² = μI, tr M = 0} has (q−1)q⁴ elements. (The Lean proof does not use the orbit count of Section 2. Instead it shows that S with multiplier μ is the set of zeros of x² + yz + uv = μ, under an explicit linear parametrisation.)
  - `TZ.level_one_factor`: F(p) = p²(p⁴−p−1)/((p−1)²(p+1)²(p²+1)) for every prime p.
  - The N₀ proof follows Section 2: Lagrangian frames, their q³ completions, the trace on the completions, and the classification of the frames with C antisymmetric.
- **Quadric recursion.** `LT.quadric_count`: for odd p and every m, p^m·Σ\_d Q\_m(d)²/p^{6m} = E(m), where Q\_m(d) = #{a² + bc = d mod p^m}. `LT.pairs_eq` identifies the left side with the number of zeros mod p^m of the split rank-6 form (a²+bc) − (a'²+b'c') (the split case q ⊥ (−q) of Section 3, unperturbed).
- **Limit.** `TZ.local_factor_limit`: Fform(E(n)) tends to p²(p⁵+p⁴−p²−p−1)/((p−1)²(p+1)³(p²+1)), where Fform(e) = p(N₀−|S|)/|G| + p²|S|e/|G|. `TZ.Fform_counts` shows that the N₀, |S| and |G| inside Fform are the Lean counts above.
- **Where the trace map is singular** (Section 1, any matrix size and any commutative ring): `LT.sq_of_anti` and `LT.anti_of_sq` (for MᵀJM = μJ, MJ is antisymmetric exactly when M² = μI), `LT.sp_iff` (sp = {JS : S symmetric}) and `LT.trace_sym_iff` (with 2 invertible, tr(AS) = 0 for all symmetric S exactly when A is antisymmetric).

Not in Lean (hand proof only):

- The lifting formula F(ℓ^n) = ℓ(N₀−|S|)/|G₁| + ℓ²|S|E(n−2)/|G₁| of Section 3. This covers the Hensel count at smooth points (Cayley chart), the slice map Ψ (cited, as in Section 3), the non-split singular model, and the perturbed-quadric lemma. (Lean has the count for the unperturbed split quadric only.)
- The uniform bound, the Corollaries, Theorem 2 (odd g), Theorem 3 (every g; Section 5) and Section 4. Section 5 uses the Lean lemmas `LT.sp_iff` and `LT.trace_sym_iff` for the nondegeneracy of B.

## Earlier claims

No earlier treatment of the trace-zero factor found. Searched:

- OpenAlex citers of the IMRN paper (18) and of Akbary–Parks and Chen–Jones–Serban;
- OpenAlex title searches;
- GitHub issue, README and code searches (the arXiv id; "Silverberg" "Stange" "Lang-Trotter"; "Lang-Trotter" "GSp"; "Cojocaru" "trace zero"; isitsolved/journal);
- DataCite;
- GitHub collections of recent AI-assisted results and a large Zenodo preprint index.

Cojocaru–Wang (Math. Z. 2026) still state the conjecture only for t ≠ 0 when g ≥ 2. For general g we also searched OpenAlex titles ("trace zero" abelian, Lang–Trotter abelian varieties, Frobenius traces abelian variety), the full text of recent papers, and GitHub issues, repositories and code ("Lang-Trotter"; "Cojocaru" "Silverberg"). Nothing found treats the trace-zero limit for g ≥ 3; Bloom's 2018 thesis (Maryland, "Lang–Trotter questions on the reductions of abelian varieties") could be read only as an abstract, which is about Frobenius fields and primality. The IMRN journal text was not read (only arXiv 1504.00902).
