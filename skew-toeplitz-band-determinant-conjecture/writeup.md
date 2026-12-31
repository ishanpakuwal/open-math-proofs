# The skew-symmetric Toeplitz band conjecture of Evans, Greene and Van Veen: a proof

**AI-assisted proof (Claude)**

**Status.**
- Proved by hand, for every even n: Steps 1–5 below.
- Complete in Lean (Lean 4 with Mathlib): [lean/SkewToeplitz.lean](lean/SkewToeplitz.lean), theorem `SkewT.egvv_conjecture`. Standard axioms only (propext, Classical.choice, Quot.sound), no `sorry`, no `native_decide`.
- Computer checks of every intermediate fact for even n ≤ 160 are in [scripts/check_proof_facts.py](scripts/check_proof_facts.py).

## The problem

R. Evans, J. Greene and M. Van Veen, *Nullities for a class of skew-symmetric Toeplitz band matrices*, Linear Algebra Appl. (2020), arXiv:2002.02550.

For 1 ≤ k < n, let A(n,k,x) be the n × n skew-symmetric Toeplitz matrix with:
- entry 1 on superdiagonals 1, …, k;
- entry −x on superdiagonals k+1, …, n−1.

Write A₀ = A(n,k,0), and let N = N(n,k) be the nullity of A₀.

**Conjecture (Introduction and Section 9 of the paper).** For even n, x = 0 is a zero of D(n,k,x) = det A(n,k,x) of multiplicity exactly N(n,k).

The authors checked it for all even n ≤ 150 and proved it for k ≥ (n−2)/2 (their Theorem 9.2). For smaller k they say it is open.

**Theorem.** The conjecture is true for every even n and every 1 ≤ k < n.

## Step 1: reduction to a form on the kernel

Let U be the skew sign matrix, U_{ij} = sgn(j−i). Then

A(n,k,x) = (1+x)A₀ − xU.

So D(n,k,x) = (1+x)ⁿ det(A₀ − tU) with t = x/(1+x). For even n, det U = 1, so U is invertible.

Write A₀ − tU = −U(tI − U⁻¹A₀). The order of the zero at x = 0 is therefore the algebraic multiplicity of the eigenvalue 0 of U⁻¹A₀. Its geometric multiplicity is N = dim K, where K = ker A₀.

The two multiplicities agree exactly when there is no Jordan chain, that is, no v ∈ K∖{0} and y with A₀y = Uv. Since A₀ is skew, im A₀ = K^⊥. Hence:

**The conjecture holds for (n,k) ⇔ the form ω(v,w) = vᵀUw is nondegenerate on K.**

N is even: n is even and A₀ is skew, so the rank of A₀ is even. If N = 0 there is nothing to prove, so from now on N ≥ 2. Also N ≤ k, so k ≥ 2, which (F1′) uses. To see N ≤ k: the low part a₀ of the vector u₀ from Step 2 is nonzero, because otherwise z^{n+k+1} would divide Φu₀, which is impossible for 0 ≠ u₀ of degree at most n. So 0 ≤ deg a₀ ≤ k−N, by Lemma 1.

## Step 2: the kernel is spanned by consecutive shifts of one vector

Identify v ∈ ℝⁿ with v(z) = Σ_{i=1}^{n} v_i zⁱ. Put

Φ(z) = Σ_{e=0}^{k−1} z^e − Σ_{e=k+1}^{2k} z^e = (1−z^k)(1−z^{k+1})/(1−z).

The i-th entry of A₀v is the coefficient of z^{i+k} in Φv. Therefore v ∈ K exactly when

Φv = z·a(z) + z^{n+k+1}·b(z), with a, b polynomials of degree at most k−1.

**Theorem A.** If K ≠ 0, there is a vector u₀, supported on [1, n−N+1], such that K = {u₀(z)c(z) : deg c ≤ N−1}. In words, K has the basis u₀, zu₀, …, z^{N−1}u₀.

*Proof.*
1. Take v₁, v₂ ∈ K with parts (a₁, b₁) and (a₂, b₂). Since v₁·Φv₂ − v₂·Φv₁ = 0,
   z(v₁a₂ − v₂a₁) = z^{n+k+1}(v₂b₁ − v₁b₂).
2. The left side has degree at most n+k, while the right side is divisible by z^{n+k+1}. So both sides vanish: v₁a₂ = v₂a₁ and v₁b₂ = v₂b₁.
3. Hence all triples (v, a, b) with v ∈ K are proportional over ℝ(z). Write them as c·(u, α, β), where (u, α, β) is a fixed triple of polynomials with gcd 1 and c ∈ ℝ[z].
4. Then Φu = zα + z^{n+k+1}β, and v = uc lies in K exactly when deg(uc) ≤ n, z divides uc, deg(αc) ≤ k−1 and deg(βc) ≤ k−1.
5. These conditions say that c lies in z^e·P_D, where P_D is the space of polynomials of degree at most D. So K = z^e u·P_{N−1}. ∎

Computer check: for all even n ≤ 120, the kernel vectors are exact shifts of each other ([scripts/kernel_shifts.py](scripts/kernel_shifts.py)).

## Step 3: the Gram matrix is skew Toeplitz

Let ρ_m = Σ_p u₀(p)u₀(p+m) be the autocorrelation of u₀. Then

ω(z^a u₀, z^b u₀) = Σ_{p,q} u₀(p)u₀(q) sgn(q+b−p−a) = g(b−a), with g(d) = Σ_m ρ_m sgn(m+d).

This uses that all indices lie in [1, n]. Since ρ is symmetric:
- g(d) = ρ_d + Σ_{|m|<d} ρ_m for d ≥ 1;
- g(−d) = −g(d).

In particular,

g(1) = ρ₀ + ρ₁ = ½ Σ_p (u₀(p) + u₀(p+1))² = ½‖(1+z)u₀‖² > 0.

**Theorem B.** If n is even and N(n,k) ≤ 2, the conjecture holds for (n,k).

*Proof.*
- N = 0: there is nothing to prove.
- N = 2: on the basis u₀, zu₀ the Gram matrix of ω is [[0, g(1)], [−g(1), 0]], and g(1) > 0. Apply Step 1. ∎

This goes well beyond the case k ≥ (n−2)/2. For even n ≤ 150 the counts of pairs (n,k) are:

| N(n,k) | 0 | 2 | ≥ 4 |
|---|---|---|---|
| pairs (n,k) | 3620 | 1716 | 214 |

For k = 300, the paper counts 27,398 values of n in [0, k²+k) with N(n,k) = 0 and 9,902 with N(n,k) = 2. Its Theorems 8.1–8.2 give the asymptotic proportions.

## Step 4: the cycle description of the low parts

Write 𝒜 = {a : v ∈ K} for the set of low parts. The map v ↦ a is injective (a determines b, below), so dim 𝒜 = N.

Φ has simple roots: the nontrivial k-th roots of unity, the nontrivial (k+1)-th roots of unity, and 1. Hence Φ divides G = za + z^{n+k+1}b exactly when G vanishes at all of them, which is equivalent to two congruences:

- (i) a ≡ −zⁿb (mod z^k − 1);
- (ii) z·a ≡ −zⁿb (mod z^{k+1} − 1).

Both congruences include the root 1, where each reduces to a(1) + b(1) = 0.

By (i), b = −(z^{−n}a mod (z^k − 1)) is determined by a. Then (ii) reads

Σ_x a_x e_{ι₁(x)} = Σ_x a_x e_{ι₂(x)} in ℝ^{ℤ_{k+1}},

for two injective maps ι₁, ι₂ : [0, k−1] → ℤ_{k+1}. Here ι₁(x) = x + 1, and ι₂ comes from the two rotations. Each map misses exactly one point of ℤ_{k+1}.

Form a graph on [0, k−1] ∪ {⋆}. For each w ∈ ℤ_{k+1}, join ι₁⁻¹(w) to ι₂⁻¹(w), using ⋆ for a missing preimage. Every vertex has degree 2, so the graph is a union of cycles. Moreover a ∈ 𝒜 exactly when a is constant on each cycle and zero on the cycle through ⋆.

Hence the indicators 1_{C₁}, …, 1_{C_N} of the N cycles avoiding ⋆ form a basis of 𝒜, and their supports are pairwise disjoint.

**Lemma 1.** Let a₀ be the low part of u₀. Then, after reordering, 1_{C_i} = λ_i z^i a₀ for i = 0, …, N−1 with λ_i ≠ 0. In particular, the supports of a₀, z a₀, …, z^{N−1} a₀ are pairwise disjoint, and deg a₀ ≤ k−N.

*Proof.*
1. By Theorem A, 𝒜 = a₀·P_{N−1}, so 1_C = a₀c_C with deg c_C ≤ N−1 for each cycle C.
2. Let x₀ = ord a₀ and d₀ = deg a₀. Then min C = x₀ + ord c_C ∈ [x₀, x₀+N−1] and max C = d₀ + deg c_C ∈ [d₀, d₀+N−1].
3. The N cycles are disjoint, so their minima are distinct. Hence the minima are exactly x₀, …, x₀+N−1. Number the cycles so that ord c_i = i. In the same way, {deg c_i} = {0, …, N−1}.
4. Since deg c_i ≥ ord c_i = i, descending induction on i gives deg c_i = i. So c_i = λ_i z^i.
5. The bound deg a₀ ≤ k−N holds because z^{N−1}a₀ ∈ 𝒜 ⊂ P_{k−1}. ∎

## Step 5: the autocorrelation lemma, and the end of the proof

Write 1/Φ = 1/(1−z^k) − z/(1−z^{k+1}). Define two-sided periodic sequences:
- f_j = a₀[(j−1) mod k], of period k;
- h_j = a₀[(j−2) mod (k+1)], of period k+1, with a₀[k] := 0.

Put e = f − h. For j ≥ 1 these are the power-series coefficients of z·a₀/Φ.

Since u₀ = z a₀/Φ + z^{n+k+1}b₀/Φ, and the second series starts at degree n+k+1, we get:

**(F1)** e_j = u₀(j) for 1 ≤ j ≤ n+k. So e = u₀ on [1, L], where L = n−N+1, and e = 0 on [L+1, L+N+k−1].

**(F1′)** e = 0 on [−k, 0].
- For 1−k ≤ j ≤ 0, both f_j and h_j equal a₀[j+k−1].
- At j = −k they are a₀[k−1] and a₀[k], and both vanish because deg a₀ ≤ k−2.

**(F2)** For 1 ≤ t ≤ N−1 and all j, f_j f_{j+t} = 0 and h_j h_{j+t} = 0. This is Lemma 1: the support of a₀ lies in [0, k−N], so the shift by t never wraps, modulo k or modulo k+1.

**Lemma 2.** ρ_m is constant for 1 ≤ m ≤ N−1.

*Proof.*
1. For 1 ≤ m ≤ N−1 and j ∈ [1, L], we have j+m ∈ [1, L+N−1]. So by (F1), ρ_m = Σ_{j=1}^{L} e_j e_{j+m}.
2. Expand e = f − h. By (F2) the products ff and hh vanish, so ρ_m = −D(m), where D(m) = Σ_{j=1}^{L} (h_j f_{j+m} + f_j h_{j+m}).
3. Use the periods. Putting i = j+k+1 gives h_j f_{j+m+1} = h_i f_{i+m}. Putting i = j−k gives f_j h_{j+m+1} = f_i h_{i+m}. Hence, for 1 ≤ m ≤ N−2,
   D(m) − D(m+1) = Σ_{i=1}^{k+1} h_i f_{i+m} − Σ_{i=L+1}^{L+k+1} h_i f_{i+m} + Σ_{i=L−k+1}^{L} f_i h_{i+m} − Σ_{i=1−k}^{0} f_i h_{i+m}.
4. Each of the four sums vanishes:
   - First sum: h_i = h_{i−k−1}, and i−k−1 ∈ [−k, 0], where h = f by (F1′). The terms become f_{i−1} f_{i+m}, a shift by m+1 ≤ N−1, so they vanish by (F2).
   - Second sum: i ∈ [L+1, L+k+1], where h = f by (F1). The terms become f_i f_{i+m} = 0 by (F2).
   - Third sum: f_i = f_{i+k}, and i+k ∈ [L+1, L+k], where f = h by (F1). The terms become h_{i+k} h_{i+m} = h_{i−1} h_{i+m}, which vanish by (F2).
   - Fourth sum: i ∈ [1−k, 0], where f = h by (F1′). The terms become h_i h_{i+m} = 0 by (F2). ∎

**End of proof.** Let R = ρ₁, the common value. For 1 ≤ d ≤ N−1,

g(d) = ρ₀ + (2d−1)R = c − δd, with c = ρ₀ − R and δ = −2R.

So the Gram matrix of ω on the basis z^t u₀ is cS − δT, where S_{ab} = sgn(b−a) and T_{ab} = b−a.

Write cS − δT = cS + (pqᵀ − qpᵀ) with p = δx, x = (0, …, N−1) and q = (1, …, 1). By the rank-two Pfaffian formula Pf(M + pqᵀ − qpᵀ) = Pf(M)(1 + qᵀM⁻¹p), using Pf S = 1, S·(1, −1, 1, …) = −q and qᵀS⁻¹x = −N/2,

Pf(cS − δT) = c^{N/2−1}(c − δN/2).

Both factors are positive:
- c − δN/2 = ρ₀ + (N−1)R = ‖u₀(1 + z + … + z^{N−1})‖²/N > 0.
- c = ρ₀ − ρ₁ > 0 by the strict Cauchy–Schwarz inequality, since u₀ has finite support.

So ω is nondegenerate on K, and Step 1 gives the conjecture. ∎

For N = 2 this is Step 3. The family n = k² − k + N, where ρ_m = −2, is a special case.

## Lean

[lean/SkewToeplitz.lean](lean/SkewToeplitz.lean) (1,953 lines) proves the conjecture as the paper states it:

```lean
theorem egvv_conjecture (n k : ℕ) (hn : Even n) (hk : 1 ≤ k) (hkn : k < n) :
    rootMultiplicity 0 (Amat n k).det = finrank ℚ (LinearMap.ker (toLin' (A0 n k)))
```

Here `Amat n k` is the n×n matrix over ℚ[x] with entry 1 at (i, j) when 0 < j − i ≤ k, −x when j − i > k, and the negatives below the diagonal. `A0 n k` is its value at x = 0, so the right side is N(n,k). The order of vanishing does not depend on the field, since the matrix has integer entries. The hypothesis k < n is not used.

The Lean proof follows Steps 1–5. Where it differs:
- Step 2 uses a kernel vector of least degree and Euclidean division in place of the gcd.
- The last step shows directly that the Toeplitz system with entries c·sgn(b−a) + 2R(b−a) has only the zero solution. Differencing consecutive rows gives c(y_a + y_{a+1}) + 2R·Σy = 0, which forces Σy = 0 and then y = 0, because N is even and c and c + NR are positive. No Pfaffian is needed.
- Step 1 is a general pencil lemma: for a skew matrix M₀, the order of det((1+x)M₀ − xU) at 0 equals dim ker M₀ whenever the form vᵀUw is nondegenerate on ker M₀. The file also proves that a skew matrix has even corank (n − N even), which gives N even.

Main parts of the file:
- `structure_thm`: Step 2.
- `had_closure`, `support_disjoint`: Step 4.
- `erep`, `hyp_holds`, `autocorr_const`, `rho_const`: Step 5.
- `G_formula`, `c_pos`, `cN_pos`, `toeplitz_nonsing`, `gram_nondeg`: Step 3 and the end of the proof.
- `pencil_mult`, `skew_corank_even`: Step 1.
- `A0_mulVec`, `poly_mem_Ker_iff`, `omega_eq_G`, `ker_finrank`: the link between matrices and polynomials.

## Earlier claims

None found. The search covered the three works citing the paper (OpenAlex), later arXiv papers on banded and skew-symmetric Toeplitz determinants, web and MathOverflow searches, GitHub issue, code and README searches, indexes of AI-written preprints and results, and DataCite (Zenodo). A conjecture of Spezia on a different skew Toeplitz matrix (OEIS A331491) is unrelated.

## Files

- [scripts/kernel_shifts.py](scripts/kernel_shifts.py) (run as `python3 kernel_shifts.py 120 2`): builds the kernel from the cycle description and checks that the kernel vectors are shifts of u₀.
- [scripts/check_lemma.py](scripts/check_lemma.py): checks the lemma for even n ≤ 150, and the determinant formula with SymPy.
- [scripts/check_conjecture.py](scripts/check_conjecture.py): checks the nondegenerate-form version of the conjecture for even n ≤ 40.
- [scripts/check_proof_facts.py](scripts/check_proof_facts.py): checks for even n ≤ 160, from the polynomial definitions: deg a₀ ≤ k−N, disjoint shifts of the support of a₀, (F1), (F1′), and e = u₀.
- [lean/SkewToeplitz.lean](lean/SkewToeplitz.lean): the complete Lean proof.
