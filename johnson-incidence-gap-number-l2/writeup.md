# The ℓ₂ gap number of the Johnson incidence graphs, and γ₂ = √3

**AI-assisted proof (Claude)**

## The question

V. Cohen-Addad, Karthik C. S. and E. Lee, "Johnson Coverage Hypothesis: Inapproximability of k-means and k-median in ℓ\_p-metrics" (arXiv 2111.10912; SODA 2022), Section 5:

> "For small values of t we can indeed obtain an improved value: it is easy to see that g₂(J(3,2,1)) = 2 by placing the six points on the vertices of a regular hexagon in the plane. On the other hand, we suspect that γ₂ ≤ 2, and confirming such a claim would also be interesting. **Open Problem 5.3.** Is γ₂ ≥ 2?"

Definitions (their Section 3.2). For q ≥ t ≥ 2, J(q,t) is the bipartite graph between the t-subsets and the (t−1)-subsets of [q], with T ~ S when S ⊂ T. A map τ into ℓ₂ is a λ-gap realization if, for some β > 0, every edge has length exactly β and every non-edge pair (T, S), S ⊄ T, has length at least λβ. The gap number g₂(J(q,t)) is the largest such λ, and γ₂ = inf over q ≥ t of g₂(J(q,t)). Their Lemma 3.8 gives g₂(J(q,t))² ≥ 2 + √(t/(t−1)), so γ₂ ≥ √3. Open Problem 5.4 asks for a closed form for γ\_p.

## Result

**Theorem.** For all t ≥ 2 and q ≥ t + 1,

  g₂(J(q,t))² = 2 + √( t(q−t+1) / ((t−1)(q−t)) ).

(For q = t there are no non-edges.) The optimum is reached by an explicit embedding in ℝ^q.

**Corollary.** γ₂ = √3, and the infimum is not attained. More generally γ₂,Δ = √(1 + 2/Δ) (see the extension below). So the answer to Open Problem 5.3 is **no**, and the authors' suspicion γ₂ ≤ 2 holds strictly. Already J(4,2) has g₂ = √(2 + √3) = (√6 + √2)/2 ≈ 1.932 < 2. For p = 2 this also gives the closed form asked for in Open Problem 5.4.

Some values of g₂(J(q,t))²: J(3,2): 4 (the hexagon), J(4,2): 2 + √3, J(5,3): 3.5, J(6,3): 2 + √2, J(7,4): 10/3. As q → ∞ with t fixed the value tends to 2 + √(t/(t−1)), the value of the authors' Lemma 3.8, so their embedding is optimal in that limit.

Write a = t − 1, m = q − t and s = √((a+1)(m+1)/(am)), so the claim is g₂² = 2 + s.

## Proof of the lower bound (an embedding)

In ℝ^q put x\_T = 1\_T for each t-set T and x\_S = r·1\_S + c·1 for each (t−1)-set S, with r = √(t m / (a(m+1))) and c = (t − a r)/q.

If |S ∩ T| = k, the squared distance is d\_k = k(1−r−c)² + (a−k)(r+c)² + (t−k)(1−c)² + (q−2t+1+k)c². A one-line computation gives d\_k − d\_{k+1} = 2r > 0. So all edges (k = t−1) have the same length, and the shortest non-edges are those with k = t − 2, at d\_{t−1} + 2r. The ratio squared is 1 + 2r/d\_{t−1}.

With this c, q·d\_{t−1} = a(m+1)r² − 2am·r + m(a+1). The chosen r maximises 2rq/(q d\_{t−1}), with value q/(√(a(a+1)m(m+1)) − am) = 1 + s (multiply by the conjugate and use q = a + m + 1). So the ratio squared is 2 + s.

## Proof of the upper bound (a dual certificate)

Let N₁ be the (t−1)-set × t-set matrix of S ⊂ T and N₂ the matrix of |S ∩ T| = t − 2. Put u = 1/(2+s) and z = 2u/(am). For any vectors x in a real inner product space, consider

  Φ(x) = Σ\_{S⊂T} ‖x\_T − x\_S‖² − z Σ\_{|S∩T|=t−2} ‖x\_T − x\_S‖².

**Claim: Φ(x) ≥ 0.** Then, for a λ-gap realization with edge length β, the number of N₁ pairs times β² is at least z λ²β² times the number of N₂ pairs, so λ² ≤ #N₁/(z·#N₂) = 2/(z a m) = 1/u = 2 + s.

Proof of the claim. Φ(x) = a\_V Σ\_S‖x\_S‖² + a\_E Σ\_T‖x\_T‖² − 2Σ M[S,T]⟨x\_S, x\_T⟩ with M = N₁ − zN₂, a\_V = (m+1)(1−u) and a\_E = t(1−u), both positive. By the Schur complement it suffices that M Mᵀ ⪯ a\_V a\_E · I on functions of (t−1)-sets.

- Counting gives W′ᵀW′N₁ = 2aN₁ + 2N₂, where W′ is the (t−2)-set × (t−1)-set inclusion matrix. So N₂ = P N₁ with P = ½W′ᵀW′ − aI, and M Mᵀ = (I − zP)² N₁N₁ᵀ, all in the Bose–Mesner algebra of the Johnson scheme J(q, t−1).
- On its j-th eigenspace V\_j (0 ≤ j ≤ min(a, m+1)), N₁N₁ᵀ has eigenvalue (t−j)(m+1−j) (the standard eigenvalues of inclusion matrices; see Delsarte, or Godsil–Meagher, *Erdős–Ko–Rado Theorems: Algebraic Approaches*, Ch. 6). The identity N₁N₁ᵀ − W′ᵀW′ = (q − 2a)I (checked entrywise) gives W′ᵀW′ the eigenvalue (a−j)(m+2−j). So P has eigenvalue c\_j = (a−j)(m+2−j)/2 − a.
- We need f(j) := (1 − z c\_j)²(t−j)(m+1−j) ≤ t(m+1)(1−u)² for every j. Direct substitution gives equality at j = 0 and j = 1. For general j, with D = (m+1)/a,

  f(1) − f(j) = j(j−1)·(−F₁)(−F₂)(−F₃) / (m²(m+1)²(s+2)² D),

  where F₁ = (m+1)(j−q)/a, F₂ = (j(m+1) − q(m+2) + a)/a and F₃ = j·F₂ − m(m+1)(2s+1). All three are negative for j ≤ min(a, m+1), since q > j and q(m+2) > a + a(m+1). So f(j) ≤ f(1) for all j. ∎

For J(4,2) the certificate is a single identity (z = 2 − √3, a\_E = 2(√3 − 1)), writing T = {i,j} and {k,l} for the other two points:

  Σ\_T [‖x\_T−x\_i‖² + ‖x\_T−x\_j‖²] − (2−√3) Σ\_T [‖x\_T−x\_k‖² + ‖x\_T−x\_l‖²] = (1/a\_E) Σ\_T ‖a\_E x\_T − x\_i − x\_j + z x\_k + z x\_l‖².

## Extension: J(q,t,s) and γ₂,Δ

The paper also uses γ\_{p,Δ} = inf over q ≥ t ≥ Δ+1 of g\_p(J(q,t,t−Δ)), where J(q,t,s) joins t-sets to s-sets by inclusion (its ζ constants in Section 3.3 are built from it). The same method gives, for all 1 ≤ s < t < q,

  g₂(J(q,t,s))² = 1 + ( s + √( ts(q−s)/(q−t) ) ) / ( s(t−s) ),

which is the theorem above when s = t − 1. As q → ∞ this tends to 1 + 1/(√(ts) − s), the value of the authors' Lemma 3.8. Every value is larger than 1 + 2/Δ (Δ = t − s, since √(t(t−Δ)) < t − Δ/2), and the values tend to it as t, q → ∞. So

  **γ₂,Δ = √(1 + 2/Δ)** for every Δ ≥ 1, never attained.

Proof, in the same two parts.

- Embedding: x\_T = 1\_T, x\_S = r·1\_S + c·1 with c = (t − sr)/q and r = √(t(q−t)/(s(q−s))). Again d\_k − d\_{k−1} = −2r, so the shortest non-edges have |S ∩ T| = s − 1. Here q·d\_edge = s(q−s)r² − 2s(q−t)r + t(q−t), and the ratio squared is 1 + q/(√(st(q−s)(q−t)) − s(q−t)), which equals the formula.
- Certificate: weights 1 on S ⊂ T and −z on |S ∩ T| = s − 1, with z = (t−s+1)/(s(q−t)μ) and μ the formula. Counting gives W′ᵀW′N₁ = (t−s+1)(sN₁ + N₂), where W′ is the (s−1)-set × s-set inclusion matrix. So N₂ = PN₁ with eigenvalue c\_j = (s−j)(q−s+1−j)/(t−s+1) − s on V\_j, and N₁N₁ᵀ has eigenvalue λ\_j = C(t−j, s−j)·C(q−s−j, t−s). With a\_V = C(q−s,t−s)(1 − 1/μ) and a\_E = C(t,s)(1 − 1/μ), we need g(j) := (1 − zc\_j)²λ\_j ≤ a\_V a\_E. Equality holds at j = 0 and j = 1 (checked symbolically). For j ≥ 1 with λ\_{j+1} > 0, g(j) − g(j+1) = λ\_j F(j)/((t−j)(q−s−j)), and writing w² = ts(q−s)/(q−t) and δ = st(t−s)/(q−t),

  F(j) = j·G₁G₂G₃ / ( s²t²(w² − st)(s² − st − s − w)² ) with G₁ = st(t−s)(2j−q)/(q−t), G₂ = st(t−s)(j−q)/(q−t) and G₃ = (t−s+2)δ·j(q−j) + s(2tw(t−s+1) + t² + w²). Since j ≤ min(s−1, q−t−1) gives 2j < q, G₁, G₂ < 0 < G₃, and w² − st = δ > 0. So F(j) ≥ 0, g decreases from j = 1 on, and the certificate is valid. ∎

`check_sdp_general.py q t s` solves the full semidefinite program: J(5,3,1), J(6,3,1), J(7,3,1), J(6,4,1), J(6,4,2), J(7,4,2), J(8,4,2) agree with the formula. `check_formula.py` also checks the general embedding and certificate (t < 30, q < t + 60). The extension is not in Lean.

## Corollary: ℓ\_p for 1 ≤ p ≤ 2 (Open Problem 5.4 on this range)

Open Problem 5.4 asks for a closed form for γ\_p. For every p in [1, 2]:

  **γ\_p = 3^{1/p}**, and more generally **γ\_{p,Δ} = (1 + 2/Δ)^{1/p}**.

For p = 1 the infimum is attained (g₁ = 3 for every J(q,t), Lemma 3.6). For p = 2 it is not attained. For 1 < p < 2, whether it is attained is open: the upper bound g₂^{2/p} for a single J(q,t) is strictly larger than 3^{1/p}.

- Lower bound (from the paper). In the embedding of Lemma 3.6 every point is a 0/1 vector. For 0/1 vectors, ‖x − y‖\_p = ‖x − y‖\_1^{1/p}. So that same embedding has ratio ((t−s+2)/(t−s))^{1/p} in ℓ\_p, for every q and t. This gives g\_p(J(q,t,s)) ≥ (1 + 2/Δ)^{1/p}.
- Upper bound (new, from the theorem above).
  - For 0 < p ≤ 2 the kernel |a − b|^p on ℝ is conditionally negative definite (Schoenberg 1938). A sum over coordinates keeps this property. So ‖x − y‖\_p^p is of negative type on any finite subset of ℓ\_p.
  - By Schoenberg's embedding theorem, D^{1/2} = ‖x − y‖\_p^{p/2} then embeds isometrically into a Euclidean space of dimension at most the number of points.
  - Hence a λ-gap realization of J(q,t,s) in ℓ\_p gives a λ^{p/2}-gap realization in ℓ₂: edges keep a common length β^{p/2}, and non-edges stay at least (λβ)^{p/2}. So g\_p(J(q,t,s)) ≤ g₂(J(q,t,s))^{2/p}.
  - The upper half of the theorem holds for every Euclidean realization, efficient or not. Taking the infimum gives γ\_{p,Δ} ≤ (γ₂,Δ)^{2/p} = (1 + 2/Δ)^{1/p}.

For p > 2, ℓ\_p is not of negative type, so this argument gives no upper bound. A lower bound still holds: **γ\_p ≥ √3 for every p > 2** (by hand). Every Euclidean realization of J(q,t) is a finite subset of ℓ₂, which embeds isometrically in L\_p, and every n-point subset of L\_p embeds isometrically in ℓ\_p^N with N ≤ n(n−1)/2 (K. Ball, Isometric embedding in ℓ\_p-spaces, European J. Combin. 11 (1990)). So g\_p(J(q,t)) ≥ g₂(J(q,t)) ≥ √3. This beats 3^{1/p} for p > 2. The upper bound for p > 2 stays open: γ\_p ≤ 3, and γ\_∞ = 3 by [CK19]. γ\_p = 3^{1/p} is also proved in Lean, by a different route (see Lean below); γ\_{p,Δ} is by hand only.

## Checks (computed)

- `check_sdp.py q t` solves the full semidefinite program for g₂(J(q,t))² (cvxpy, Clarabel). For J(3,2) … J(7,2) and J(4,3) … J(6,3) the values agree with the formula to 8 digits.
- `check_formula.py` checks the embedding's ratio for 2 ≤ t ≤ 5, t < q ≤ t + 4; the eigenvalue conditions of the certificate for t < 60, q < t + 200; and the J(4,2) identity on random vectors.

## Lean

`lean/JohnsonGap.lean` (Mathlib v4.36.0, standard axioms only, no `sorry`, no `native_decide`) settles Open Problem 5.3:

- `IsGapRealization q t τA τB lam β`: every edge (S ⊆ T) has length exactly β > 0 and every non-edge length at least lam·β (Definition 3.3; τA on the t-subsets, τB on the (t−1)-subsets of `Fin q`).
- `gapSet q t`: the gaps realized in some `EuclideanSpace ℝ (Fin n)`, any n; `g2 q t` is its supremum in `EReal` (so it is ⊤ when there are no non-edges); `gamma2 = ⨅ q, ⨅ t, ⨅ (_ : t ≤ q), g2 q t` (Definition 3.10). Allowing every finite dimension and dropping the efficiency requirement can only make `g2` larger, so the upper bounds below also hold for the paper's definition.
- `j42_le`: in any real inner product space, a gap realization of J(4,2) has lam ≤ √(2 + √3). The proof is the sum-of-squares identity above (`sum_identity`).
- `g2_J42_le : g2 4 2 ≤ √(2 + √3)`, `sqrt_lt_two : √(2 + √3) < 2`, and the headline `not_gamma2_ge_two : ¬ (2 ≤ gamma2)`.

`lean/JohnsonGamma.lean` (910 lines, same conditions, compiles in under 30 s) proves the two limits in full, with the same definitions:

- `JG.gamma2_eq : gamma2 = √3`.
- `JG.gammaP_eq : gammaP p = 3^(1/p)` for `1 ≤ p ≤ 2`. Here `gapSetP`, `gP` and `gammaP` are as above with `EuclideanSpace` replaced by `PiLp p (Fin n → ℝ)`, the space ℓ\_p^n. This settles Open Problem 5.4 on [1,2].
- Lower bounds: the 0/1 embedding (`sqrt3_mem`, `three_rpow_mem`).
- Upper bound: a three-step walk inequality instead of the Johnson eigenvalues. Pick an edge (T,S), a t-set T′ ⊇ S and a (t−1)-set S′ ⊆ T at random. For any vectors f, g, the average of ‖f(T′) − g(S′)‖² is at most 3ab times the average edge value, where a = q − t + 1 and b = t are the two degrees (`Walk.walk`, from ‖b·G − a·H‖² ≥ 0; this is an inequality of Enflo/Markov type). For each edge exactly a + b − 1 of these paths end in an edge and the rest end in a non-edge (`bad_edge`). So lam²(q − t)(t − 1) ≤ 3t(q − t + 1) (`bound`), and q = 2t gives g₂(J(2t,t)) ≤ √(3(t + 1)/(t − 1)) → √3.
- For p < 2 the same walk is applied coordinatewise to s ↦ exp(i·s·x) and transferred with |x|^p = c\_p ∫₀^∞ (1 − cos(sx)) s^(−1−p) ds (`Kern.transfer`), which gives lam^p(q − t)(t − 1) ≤ 3t(q − t + 1) (`bound_p`).

The exact finite formula for g₂(J(q,t)) and the J(q,t,s) extension (γ₂,Δ and γ\_{p,Δ}) are by hand only: on J(q,t,t−Δ) the walk still gives only √3.

## Notes

- The paper's own Lemma 3.8 already gives embeddings whose gap tends to √3, so γ₂ ≥ √3 is theirs. What is new here is the matching upper bound γ₂ ≤ √3, and the exact value for every finite q and t.
- No earlier answer was found. Searched: GitHub issues and READMEs by arXiv id and "Johnson coverage"; collections of AI-written results; DataCite; the arXiv listing (only v1, unchanged); and the citing papers that build on these gadgets (arXiv 2405.13877, 2412.03332, 2306.02189, 2611.14892, 2611.24611), none of which revisits γ₂. All citers were checked: 36 of them on arXiv by full-text search, none revisits γ₂ or γ\_p. Two Zenodo citers and the SIAM journal version were not read.
