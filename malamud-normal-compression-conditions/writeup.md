# Malamud's necessary conditions for compressions of normal matrices are not sufficient

**AI-assisted proof (Claude)**

**Lean status:** complete.

## The question

S. M. Malamud, *Inverse spectral problem for normal matrices and a generalization of the Gauss–Lucas theorem*, arXiv math/0304158 (v3, July 2003); published as *Inverse spectral problem for normal matrices and the Gauss–Lucas theorem*, Trans. Amer. Math. Soc. 357 (2005) 4043–4064.

For a list z = (z\_1, …, z\_m) of complex numbers put C\_k(z) = (z\_{i\_1} ⋯ z\_{i\_k})\_{i\_1<⋯<i\_k}, a list of length C(m,k) (formula (3.6)). For lists x of length l and y of length N with l ≤ N, Definition 2.3 writes x ≺\_uds y when x can be extended to a list x̃ of length N with x̃ = O y for a unitary-stochastic N×N matrix O, that is O\_ij = |U\_ij|² for a unitary U.

Theorem 3.7 solves the inverse problem for compressions of codimension one. Corollary 3.10 gives necessary conditions in any codimension: if A is a normal n×n matrix with spectrum λ = (λ\_1, …, λ\_n), P is an m-dimensional orthogonal projection and μ = (μ\_1, …, μ\_m) is the spectrum of B = PA|\_{PC^n}, then

  (3.9)  C\_k(μ − α) ≺\_uds C\_k(λ − α)  for every α ∈ ℂ and every k = 1, …, m.

Final remark 2 of the paper says: "We do not know whether the relations (3.9) are also sufficient."

### The exact wording

Corollary 3.10 (arXiv v3, p. 15): "Let A be a normal matrix with the spectrum {λ1, ..., λn} and P an m(≤ n)-dimensional orthoprojection in C^n. Let also B := P A⌈P C^n and σ(B) := (µ1, ..., µm). Then C\_k({µj − α}\_1^m) ≺uds C\_k({λj − α}\_1^n) (3.9) for all k, 1 ≤ k ≤ m."

Final remarks, p. 23: "2) We do not know whether the relations (3.9) are also sufficient."

Neither the corollary nor the remark, nor Theorem 3.7 and Proposition 3.6 that it rests on, puts any restriction on the λj: any complex numbers are allowed, real and collinear ones included. For m = n − 1 Theorem 3.7 shows that (3.7) with k = n − 1 is already sufficient, so the question only has content for m ≤ n − 2; our example has n = 4 and m = 2.

## Answer

No. The conditions (3.9) are not sufficient, already for a 4×4 matrix and m = 2.

**Theorem.** Let λ = (0, 1, 2, 3) and μ = (3/4, 1/2).

1. The pair (λ, μ) satisfies (3.9) for k = 1, 2 and every α ∈ ℂ. One unitary-stochastic matrix serves for every α, so the stronger form in Remark 3.4 holds as well.
2. No normal 4×4 matrix with spectrum λ has a 2-dimensional compression with spectrum μ.

### Part 1: the conditions hold

*k = 1.* Let R(t) be the 2×2 rotation with entries cos t, sin t, and let U = R(θ) ⊗ R(φ) with cos²θ = 15/16 and cos²φ = 3/8. Index C⁴ by pairs (i, j) ∈ {0,1}², with (i, j) corresponding to the eigenvalue 2i + j. U is orthogonal, so O = (|U\_ab|²) is unitary-stochastic. Its first two rows are

  (15/16·3/8, 15/16·5/8, 1/16·3/8, 1/16·5/8) and (15/16·5/8, 15/16·3/8, 1/16·5/8, 1/16·3/8),

and (Oλ)\_1 = (75 + 6 + 15)/128 = 3/4 and (Oλ)\_2 = (45 + 10 + 9)/128 = 1/2. The rows of O sum to 1, so (O(λ − α))\_r = (Oλ)\_r − α for every α. Hence μ − α consists of the first two entries of O(λ − α), which is C\_1(μ − α) ≺\_uds C\_1(λ − α) for all α at once.

*k = 2.* Here C\_2(μ − α) has a single entry, (3/4 − α)(1/2 − α) = α² − (5/4)α + 3/8. Put weight 15/16 on the pair {0, 1} and weight 1/16 on the pair {2, 3}. Then

  (15/16)(0 − α)(1 − α) + (1/16)(2 − α)(3 − α) = α² − (15/16 + 5/16)α + 6/16 = α² − (5/4)α + 3/8.

The vector (√(15/16), 0, 0, 0, 0, √(1/16)) is the first row of a 6×6 rotation, namely a plane rotation in coordinates 1 and 6. So these weights form the first row of a unitary-stochastic 6×6 matrix, and C\_2(μ − α) ≺\_uds C\_2(λ − α), again for all α at once.

### Part 2: no such compression exists

A normal matrix with real spectrum is Hermitian, so A = V diag(0,1,2,3) V\* with V unitary. Let B be the compression of A to a 2-dimensional subspace S. Suppose B has spectrum (3/4, 1/2). Then B is Hermitian and x\*Bx ≤ (3/4)‖x‖² for every x ∈ S. The subspace S meets the 3-dimensional span of the eigenvectors for the eigenvalues 1, 2, 3 in a nonzero vector w, and w\*Aw ≥ ‖w‖². But w\*Aw = w\*Bw ≤ (3/4)‖w‖², a contradiction. This is the Cauchy interlacing inequality: the largest eigenvalue of an m-dimensional compression is at least λ\_{n−m+1}, which here equals 1.

### Why (3.9) cannot see this

For m = 2 and real λ, μ, every nonreal α makes the map (s, q) ↦ α² − sα + q a real-linear bijection of ℝ² onto ℂ. So the k = 2 condition for all α says exactly that

  (μ\_1 + μ\_2, μ\_1μ\_2) ∈ conv{(λ\_i + λ\_j, λ\_iλ\_j) : i < j}.

Together with the k = 1 condition, this is a statement about the sum and product of μ, plus a partial majorization. It does not force interlacing. For example, (3/4, 3/4) and (9/10, 9/10) also satisfy (3.9) against (0, 1, 2, 3).

The same example works for every n ≥ 4 with m = 2. Take λ = (0, 1, 2, 3, c\_5, …, c\_n) with every c\_i ≥ 3, and use the same witnesses on the first four coordinates. The largest eigenvalue of a 2-dimensional compression is then at least the second largest eigenvalue, which is ≥ 3.

## Checks

`check.py` verifies both witnesses in exact rational arithmetic: the row values 3/4 and 1/2, the doubly stochastic structure, and the weighted sum and product for k = 2. It also tests the polynomial identity at 1,000 random complex α. Finally it samples 20,000 random 2-dimensional compressions of diag(0,1,2,3): the smallest largest-eigenvalue found was 1.03.

## Earlier work

No earlier answer to this remark was found (searched 29 December 2026). The search covered GitHub issues, code and READMEs (arXiv id, author, topic), indexes of AI-written preprints and results, DataCite, and the titles of all 93 works that OpenAlex lists as citing the arXiv or journal version. Two of those works were read: Queiró and Duarte, *Imbedding conditions for normal matrices* (LAA 430 (2008)), which mentions Malamud only in its introduction; and Holbrook, Mudalige and Pereira, *Normal matrix compressions* (arXiv 1203.3908), which does not cite him. A 2026 Zenodo record by S. Schubr, *An inertia criterion for normal compressions of codimension two*, treats a related but different question (normal compressions, asked by Audenaert and Kittaneh); only its abstract was read. The published Trans. AMS version could not be read, so it was not checked whether the remark survives there. The arXiv v3 text was used throughout.

The counterexample is elementary: for real spectra the conditions (3.9) do not force Cauchy interlacing.

## Lean

The whole theorem is checked in Lean 4 with Mathlib (`lean/Malamud.lean`, 485 lines, one file). The main statement is `Malamud.conditions_not_sufficient`. It uses only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`), assumes nothing else, and compiles cleanly.

- Conditions (3.9) are defined as in the paper. `Ck k x` is the vector of products of `x` over the k-subsets. `UdsMaj x y` is Definition 2.3: there is an injection `e` of the index set of `x` into that of `y` and a unitary `U` with `x i = Σ_j |U (e i) j|² y j`. `Cond39 λ μ` says that `UdsMaj (Ck k (μ - α)) (Ck k (λ - α))` holds for every complex `α` and every `k = 1, ..., m`.
- A normal matrix is `IsStarNormal A`, and "spectrum λ" is stated as `A.charpoly = ∏ (X - λ_i)`. A compression is `Vᴴ A V` with `Vᴴ V = 1`.
- The witnesses for k = 1 and k = 2 are the rotations in Part 1. The impossibility follows Part 2: normal with real spectrum gives Hermitian, then the spectral theorem and a 2×2 form bound replace Cauchy interlacing.
