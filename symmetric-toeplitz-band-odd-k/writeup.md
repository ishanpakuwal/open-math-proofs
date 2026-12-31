# Two conjectures of Evans, Greene and Van Veen on 0-1 symmetric Toeplitz band matrices (odd k)

**AI-assisted proof (Claude)**

**Status.**
- Conjectures 6.4 and 6.5 are proved below, for every odd k and every n ≥ 1.
- Both are fully checked in Lean ([lean/SymToeplitz.lean](lean/SymToeplitz.lean), standard axioms only); see the Lean section.
- The steps were checked against direct nullity computations for odd k ≤ 15 and n over a full period ([verify.py](scripts/verify.py)).
- [t1.py](scripts/t1.py) checks all six Conjectures 6.1–6.6 numerically for odd k ≤ 9.
- **Conjectures 6.1, 6.2 and 6.6** are proved in the companion file [extension-6.1-6.2-6.6.md](extension-6.1-6.2-6.6.md), also fully in Lean ([lean/SymToeplitzExt.lean](lean/SymToeplitzExt.lean)). So five of the paper's six conjectures are settled for every odd k; **Conjecture 6.3** (W′₁(k)/k² → 0) is open, with numerics and a reduction in the companion file.

## The problem

Source: R. Evans, J. Greene, M. Van Veen, *Nullities for a class of 0-1 symmetric Toeplitz band matrices*, Electron. J. Linear Algebra 37 (2021), DOI 10.13001/ela.2021.5705.

Definitions:
- S(n,k) is the n×n symmetric Toeplitz matrix with 1 on the first k superdiagonals and the first k subdiagonals, and 0 elsewhere (including the diagonal). Its nullity is N₀(n,k).
- A(n,k) is the skew-symmetric analogue: +1 on the first k superdiagonals, −1 on the first k subdiagonals. Its nullity is N(n,k).
- G(n,k) is the directed graph of the earlier paper (Evans, Greene, Van Veen, LAA 2020, arXiv 2002.02550, Section 2). Its vertices are 0, …, k and its edges are (i+n−2) mod (k+1) → (i+n−1) mod k for 1 ≤ i ≤ k. That paper's Theorem 2.1 says N(n,k) is the number of cycles of G(n,k).

The conjectures, for odd k:
- **Conjecture 6.4.** If G(n,k) has a cycle of even length, then N₀(n,k) = 0.
- **Conjecture 6.5.**
  - N₀(n,k) ∈ {N(n,k), 0, 1}.
  - If N₀ > 1, then N₀ = N.
  - If N₀ = 1, then n is odd and N₀ ≤ N, with equality if the null space is spanned by a skew-symmetric vector.

**Theorem.** Both conjectures hold for every odd k ≥ 1 and every n ≥ 1.

## Step 1: the kernel as a linear system on two short polynomials

Identify a vector v ∈ ℚⁿ with v(z) = Σ_{i=1}^{n} v_i zⁱ. Put Φ₀ = σ_k·(1 + z^{k+1}) and Φ = σ_k·(1 − z^{k+1}), where σ_k = 1 + z + … + z^{k−1}.

The coefficient of z^{i+k} in Φ₀v is (S v)_i, and likewise for Φ and A. So v ∈ ker S if and only if Φ₀v = z·a + z^{n+k+1}·b for some polynomials a, b of degree < k. Indeed, deg Φ₀ = 2k, so for k < j ≤ n + k the coefficient of z^j in Φ₀v only involves entries of v inside the band; the low coefficients (z¹ to z^k) and the high ones (z^{n+k+1} to z^{n+2k}) are unconstrained and give a and b.

Conversely, every pair (a, b) with Φ₀ dividing z·a + z^{n+k+1}·b gives exactly one kernel vector. So
N₀ = dim{(a,b) : deg a, deg b < k, Φ₀ divides a + z^m·b}, where m = n + k.
The same holds for N with Φ in place of Φ₀.

For odd k, σ_k and 1 + z^{k+1} are coprime. A common root ζ would satisfy ζ^k = 1 and ζ^{k+1} = −1, so ζ = −1, but (−1)^k = −1 ≠ 1. Also, σ_k divides a polynomial P exactly when P mod (z^k − 1) equals λσ_k for some constant λ. Write m = pk + r = q(k+1) + s with 0 ≤ r < k and 0 ≤ s ≤ k, and put ε = (−1)^q. Set a_k = b_k = 0. Then the divisibility conditions become two families of equations:

- (I) a_j + b_{(j−r) mod k} = λ for j = 0, …, k−1. These come from P mod (z^k − 1).
- (II) for S: a_{j′} = g_{j′}·b_{(j′−s) mod (k+1)} for j′ = 0, …, k, where g_{j′} = −ε if j′ ≥ s and g_{j′} = +ε if j′ < s. These come from P mod (z^{k+1} + 1), using z^m ≡ ε z^s.
- (II′) for A: a_{j′} = −b_{(j′−s) mod (k+1)}. Here z^m ≡ z^s mod (z^{k+1} − 1).

The unknowns are a_0, …, a_{k−1}, b_0, …, b_{k−1} and λ.

## Step 2: the graph

Join a_j to b_{(j−r) mod k} by a type-I edge and a_{j′} to b_{(j′−s) mod (k+1)} by a type-II edge.
- Every vertex has degree 2, except a_k and b_k, which have only a type-II edge.
- So the graph is a path from a_k to b_k together with disjoint cycles that alternate between the two edge types.

Following a type-I edge and then a type-II edge maps a_j to a_{T(j)}, where T(j) = ((j − r) mod k + s) mod (k+1). The edge i of G(n,k) is T(v) → v for v = (i+n−1) mod k, because r ≡ n (mod k) and s ≡ n−1 (mod k+1). So the cycles of T are exactly the cycles of G(n,k), with the same lengths. Write h for the number of a-vertices other than a_k on the path. If G(n,k) has N cycles, all of length ℓ (see Step 3), then k = h + Nℓ.

**Skew case (II′).** Along a cycle, a ↦ λ − a ↦ a − λ, so going once around adds −ℓλ. If there is a cycle, this forces λ = 0. On the path, a_k = 0 gives successive values 0, λ, 2λ, …, which forces hλ = 0. Since k ≥ 1, there is a cycle or h ≥ 1, so λ = 0. Each cycle then carries one free value. So N = number of cycles. This recovers the earlier paper's Theorem 2.1.

**Symmetric case (II).** One step a ↦ g(λ − a) is affine with slope −g = ±1. Going once around a cycle C gives a ↦ μ_C·a + κ_C·λ, where:
- μ_C is the product of the ℓ slopes;
- κ_C is a sum of ℓ terms ±1, so κ_C ≡ ℓ (mod 2).

The path starts with the type-II edge at a_k, so along the path T is followed backwards: a_k, then b_{(k−s) mod (k+1)}, then a_{T⁻¹(k)}, and so on. On the path, a_k = 0 forces b = 0. The later a-values are c_iλ with integers c_i ≡ i (mod 2). The end b_k = 0 gives c_hλ = 0, with c_h ≡ h (mod 2).

## Step 3: all cycles have the same length and the same slope product

**Rotation lemma.** Place 0, …, k on a circle. Then T(j) = R_s(ρ(j)) on j ∈ {0, …, k−1}, where:
- ρ is the rotation j ↦ (j−r) mod k of the k points 0, …, k−1, in their circular order;
- R_s is the rotation by s of all k+1 points.

So T preserves the circular order of any three points of its domain. Let O₁ and O₂ be two cycles of T. Then T is an order-preserving bijection of the circularly ordered set O₁ ∪ O₂, so it is a rotation of that set by some c. All orbits of a rotation of M points by c have length M/gcd(M,c) and wind c/gcd(M,c) times around the circle. Hence:
- all cycles have the same length ℓ and the same winding number w;
- gcd(ℓ, w) = 1. This follows by applying the same argument to one cycle, on which T acts as a rotation of that cycle with a single orbit. When there is only one cycle, this one-cycle argument is the whole lemma.

Here the winding number w of a cycle is measured on the full circle of k+1 points: it is the sum, over the steps j ↦ T(j) of the cycle, of the clockwise distance from j to T(j), each in [0, k+1), divided by k+1. Crossing the cut of the circle is the same event whether positions are counted among all k+1 points or only among the points of O₁ ∪ O₂. So w equals the winding of the rotation on O₁ ∪ O₂.

**Slope product.** −g_{j′} = ε·(−1)^{[j′ < s]}, and j′ = T(j) < s happens exactly when R_s wraps around. Let:
- W be the number of wraps of R_s along a cycle;
- A be the number of wraps of ρ (steps with j < r).

Then μ_C = ε^ℓ(−1)^W. The total displacement around the cycle is zero, which gives ℓ(s − r) + kA − (k+1)W = 0. Since s − r = pk − q(k+1), this reads k(ℓp + A) = (k+1)(ℓq + W). So ℓq + W = kt for an integer t, and μ_C = (−1)^{ℓq+W} = (−1)^{kt} = (−1)^t, because k is odd.

The step j ↦ T(j) moves by d_j = s − r − [j < r] (mod k+1), and Σ d_j = (k+1)(W − A).
- If s > r, every d_j ≥ 0, so W − A = w.
- If s < r, every d_j < 0, so W − A = w − ℓ.
- If s = r, then either every cycle is a fixed point (d_j = 0 and W − A = w = 0), or every d_j on the cycles is −1 (W − A = w − ℓ). Both cases are uniform over cycles, because all cycles have the same length.

Subtracting the two displacement identities gives t = ℓ(p − q) − (W − A). This is the same for every cycle. So all cycles have the same slope product μ = (−1)^t. Moreover, if ℓ is even, then w is odd, so t is odd and μ = −1.

## Step 4: the conjectures

**Case μ = +1** (so ℓ is odd). Each cycle carries one free value and gives the condition κ_Cλ = 0. Since κ_C is odd, λ = 0. So N₀ = number of cycles = N.

**Case μ = −1, or no cycles.** Each cycle value is determined by λ, since 2a = κ_Cλ. So N₀ = dim{λ : c_hλ = 0} ∈ {0, 1}. Moreover, N₀ = 1 forces c_h = 0, so h is even.

This proves the first two parts of Conjecture 6.5.

**Conjecture 6.4.** If ℓ is even, then μ = −1 by Step 3. Also h = k − Nℓ is odd, so c_h ≠ 0 and N₀ = 0.

**N₀ = 1.** Either μ = +1 and N = 1, or μ = −1 or there are no cycles, with h = k − Nℓ even. In the second case Nℓ is odd, so N is odd and N ≥ 1 ≥ N₀. In both cases N is odd. The rank of a skew-symmetric matrix is even, so n ≡ N (mod 2), and n is odd.

**The skew-symmetric clause.**
- Φ₀ is palindromic. Reversal v ↦ z^{n+1}v(1/z) sends (a, b) to (b*, a*), where p* = z^{k−1}p(1/z).
- Evaluating (I) at z = 1 gives kλ = a(1) + b(1). This is unchanged by the reversal. So a skew-symmetric kernel vector has λ = 0.
- When μ = −1 or there are no cycles, every value is a multiple of λ. So a nonzero kernel vector has λ ≠ 0 and is not skew-symmetric.
- Hence a skew-symmetric generator can occur only in the case μ = +1, where N₀ = N. ∎

## Lean

[lean/SymToeplitz.lean](lean/SymToeplitz.lean) (2,300 lines, Lean 4 with Mathlib) proves `SymT.conjecture_6_4` and `SymT.conjecture_6_5`. `#print axioms` lists only propext, Classical.choice and Quot.sound.

- The statements use the paper's objects: S(n,k) (`Smat`), A(n,k) (`Amat`), their nullities over ℚ (`N0`, `NN`), and G(n,k) given by its edges (i+n−2) mod (k+1) → (i+n−1) mod k (`GEdge`), with a cycle meaning distinct vertices joined in cyclic order (`GCycle`).
- Nothing about N(n,k) or G(n,k) is assumed. The file proves that both nullities equal the dimensions of the reduced systems of Steps 1–2, and that the cycles of G(n,k) are the cycles of T.
- The rotation lemma is done with the increasing lift F(x) = x + s − r − [x mod (k+1) < r] of T. Two facts about increasing maps that commute with x ↦ x + (k+1) give equal lengths and windings and gcd(ℓ, w) = 1.
- The skew-symmetric clause is stated as "if the null space contains a nonzero skew-symmetric vector (v_{n+1−i} = −v_i), then N₀ = N". When N₀ = 1 this is the paper's hypothesis. The proof uses λ = 2·Σ vᵢ for kernel vectors of S, which follows from evaluating at z = 1. This replaces the reversal argument above.

## Earlier claims

We found no earlier proof. Searched: GitHub issue, code and README searches (title, authors, "symmetric Toeplitz band", "Toeplitz band" nullity); indexes of AI-written preprints and results; OpenAlex (the ELA paper has no citers; the three citers of the authors' 2020 skew-symmetric paper, and all of the authors' later papers, are on other questions); DataCite (Zenodo); a web search including MathOverflow. The only hit, hoechp/ultracomplexmath on GitHub, cites the paper as unrelated prior art.

The skew-symmetric companion paper (Linear Algebra Appl. 2020, arXiv 2002.02550) is the source of the graph G(n,k) and of Theorem 2.1 used here; its own determinant conjecture is [result 224](../skew-toeplitz-band-determinant-conjecture/writeup.md) in this repository. Conjectures 6.1, 6.2 and 6.6 are treated in [extension-6.1-6.2-6.6.md](extension-6.1-6.2-6.6.md); Conjecture 6.3 is open.

## Files

- [scripts/nul.py](scripts/nul.py): rank and null space mod a large prime.
- [scripts/t1.py](scripts/t1.py): numerical checks of Conjectures 6.2, 6.5 and 6.6 (run from the scripts folder; a few seconds) for odd k ≤ 9.
- [scripts/verify.py](scripts/verify.py): compares the model of Steps 1–4 with direct nullities for odd k ≤ 15 (about 8 minutes). It asserts uniform slope products, odd ℓ when μ = +1, and c_h ≠ 0 when ℓ is even.
