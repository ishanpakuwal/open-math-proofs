# The roots of the Ehrhart polynomial are not bounded by the successive minima in mean square

**AI-assisted proof (Claude)**

**Lean status:** The counterexample in dimension 3 (c = 9), which answers Problem 5.1 as asked, is complete in Lean (`HSW.problem_5_1_fails`, `HSW.problem_5_1_counterexample`). The family P\_c and the extension to every dimension n ≥ 4 are by hand.

## The question

M. Henk, A. Schürmann and J. M. Wills, *Ehrhart polynomials and successive minima*, Mathematika 52 (2005) 1–16 (arXiv:math/0507528), Section 5, Problem 5.1.

Notation:

- P^n\_0 is the set of 0-symmetric lattice polytopes of dimension n in R^n.
- For P in P^n\_0, the Ehrhart polynomial is G(kP) = #(kP ∩ Z^n) = Σ\_{i=0}^n G\_i(P) k^i.
- The numbers γ\_i(P) are defined by G(s,P) = Σ G\_i(P) s^i = Π\_{i=1}^n (1 + s/γ\_i(P)). So −γ\_i(P) are the complex roots.
- λ\_i(P) = min{λ > 0 : dim(λP ∩ Z^n) ≥ i} are Minkowski's successive minima.

The authors prove Σ γ\_i ≤ Σ λ\_i/2 (their Theorem 1.2). In the plane they also derive Σ γ\_i² ≤ Σ (λ\_i/2)². They then ask:

> **Problem 5.1.** Let P ∈ P^n\_0. Is it true that Σ\_{i=1}^n γ\_i(P)² ≤ Σ\_{i=1}^n (λ\_i(P)/2)² ?

As the paper notes, Σ γ\_i² = (G\_{n−1}² − 2 G\_n G\_{n−2}) / G\_n².

## Result

**Theorem.** The answer is no in every dimension n ≥ 3.

1. **The example.** Let P = conv{±e\_1, ±e\_2, ±(1,1,9)} ⊂ R³. Then
   - G(kP) = 12k³ + 3k² − 3k + 1,
   - λ(P) = (1/3, 1, 1),
   - Σ γ\_i² = 9/16 = 81/144, while Σ (λ\_i/2)² = 19/36 = 76/144.
2. **A family.** Let P\_c = conv{±e\_1, ±e\_2, ±(1,1,c)}. The inequality fails for c = 9, c = 11 and every c ≥ 12, and holds with equality for c = 8 and c = 10. As c → ∞ the left side tends to 1 and the right side to 1/2.
3. **All n ≥ 3.** The polytope P × [−1,1]^{n−3} is a counterexample in dimension n, with the same gap.

## Proof

### The polytope

Write A = (e\_1 | e\_2 | (1,1,c)), so P\_c = A·C\*, where C\* = conv{±e\_i} is the cross-polytope. From A^{-1}x = (x\_1 − x\_3/c, x\_2 − x\_3/c, x\_3/c) we get

  P\_c = { x : |c x\_1 − x\_3| + |c x\_2 − x\_3| + |x\_3| ≤ c }.

So P\_c has gauge (norm) ‖x‖ = (|c x\_1 − x\_3| + |c x\_2 − x\_3| + |x\_3|)/c. Its volume is G\_3 = |det A|·vol(C\*) = 4c/3.

**Key inequality.** If x ∈ Z³ and (x\_1, x\_2) ≠ (0,0), say x\_1 ≠ 0, then

  |c x\_1 − x\_3| + |x\_3| ≥ c|x\_1| ≥ c, so ‖x‖ ≥ 1.

Points (0,0,z) have ‖(0,0,z)‖ = 3|z|/c.

### Successive minima (c ≥ 3)

- **λ\_1 = 3/c.** The point (0,0,1) gives 3/c. By the key inequality every other nonzero lattice point has gauge at least 1 or at least 3/c.
- **λ\_2 = λ\_3 = 1.** Every lattice point outside the line R e\_3 has gauge at least 1, so λ\_2 ≥ 1. The points e\_1 and e\_2 have gauge 1.

So Σ (λ\_i/2)² = 9/(4c²) + 1/2.

### Lattice points of P\_c and of its interior

- **Points with (x\_1,x\_2) = (0,0).** These are the points (0,0,z) with 3|z| ≤ c, so there are 2⌊c/3⌋ of them besides the origin. They are interior exactly when 3|z| < c.
- **Points with x\_3 = 0.** Besides the origin these are ±e\_1 and ±e\_2, and all four lie on the boundary.
- **Points with (x\_1,x\_2) ≠ (0,0) and x\_3 ≠ 0.** By the key inequality such a point lies in P\_c only if equality holds throughout. Then c x\_2 = x\_3, and c x\_1 = x\_3 or x\_3 = 0. That leaves only ±(1,1,c), on the boundary.

Hence #(P\_c ∩ Z³) = 7 + 2⌊c/3⌋ and #(int P\_c ∩ Z³) = 1 + 2⌊(c−1)/3⌋.

### Ehrhart coefficients

We use G\_0 = 1, G\_3 = vol = 4c/3, and two facts the paper recalls in its §1:

- G(1·P) = 1 + G\_1 + G\_2 + G\_3;
- Ehrhart–Macdonald reciprocity, G(int P) = −(1 − G\_1 + G\_2 − G\_3).

From these, G\_2 = (#P − #int P − 2)/2 and G\_1 = #P − 1 − G\_3 − G\_2. Therefore:

- G\_2 = 3 if 3 | c, and G\_2 = 2 otherwise;
- G\_1 = 6 + 2⌊c/3⌋ − 4c/3 − G\_2.

For c = 9 this gives #P = 13, #int P = 5, G = 12k³ + 3k² − 3k + 1, and

  Σ γ\_i² = (G\_2² − 2G\_3G\_1)/G\_3² = (9 + 72)/144 = 9/16 > 19/36 = 1/36 + 1/4 + 1/4.

### The family

**c ≥ 13.** Here G\_2 ≥ 2, G\_3 = 4c/3, and −G\_1 ≥ 2c/3 − 4, using 2⌊c/3⌋ ≤ 2c/3 and G\_2 ≥ 2. Hence

  Σ γ\_i² ≥ (4 + 2·(4c/3)(2c/3 − 4)) / (16c²/9) = 1 − 6/c + 9/(4c²).

Subtracting the right side gives Σ γ\_i² − Σ (λ\_i/2)² ≥ 1/2 − 6/c > 0.

**3 ≤ c ≤ 12.** The exact values are listed by `check_family.py`. The inequality fails for c = 9, 11, 12, is an equality for c = 8, 10, and holds otherwise.

### Higher dimensions

Let Q = P × [−1,1]^m.

- The Ehrhart polynomial is multiplicative, because kQ ∩ Z^{3+m} = (kP ∩ Z³) × (k[−1,1]^m ∩ Z^m). Each factor [−1,1] contributes 1 + 2s, that is, γ = 1/2.
- The successive minima of a product are the merged lists of the factors' minima. For every λ, dim span(λQ ∩ Z^{3+m}) is the sum of the dimensions for the two factors, since λQ ∩ Z^{3+m} = (λP ∩ Z³) × (λ[−1,1]^m ∩ Z^m). Each factor [−1,1] contributes λ = 1.

So each extra factor adds 1/4 to both sides, and the gap 5/144 survives in every dimension 3 + m.

### Remarks

- The violation comes from a negative coefficient G\_{n−2}, which is possible for lattice 3-polytopes (as for Reeve tetrahedra). Two of the three roots are not real here: for c = 9 the roots of G are −γ\_i ≈ −0.740 and 0.245 ± 0.229i.
- The authors' planar result and their Theorem 1.2 are of course unaffected.

## Lean

`lean/EhrhartSuccessiveMinima.lean` (744 lines; Lean 4.36.0 with Mathlib) checks the example c = 9 in dimension 3 from the paper's definitions. It compiles against Mathlib, and the main theorems use only the standard axioms (propext, Classical.choice, Quot.sound). Nothing is assumed.

- **The polytope.** `P` is `convexHull ℝ {v1, -v1, v2, -v2, v3, -v3}` in `Fin 3 → ℝ`, with v1 = (1,0,0), v2 = (0,1,0) and v3 = (1,1,9). The file proves:
  - P is symmetric about the origin;
  - the origin is an interior point;
  - P equals the inequality form `|9x₁ − x₃| + |9x₂ − x₃| + |x₃| ≤ 9`.
- **Ehrhart polynomial.** `card_lattice_smul_P` states that for every natural k, `#{z ∈ ℤ³ : z ∈ kP} = 12k³ + 3k² − 3k + 1`. Mathlib has no Ehrhart theorem, so the count is proved directly.
  - An explicit bijection, with its inverse, matches the lattice points of kP with 72 shifted copies of {s ∈ ℕ³ : 9(s₁+s₂+s₃) + w ≤ 9k}, one for each residue of x₃ mod 9 and each choice of three signs.
  - The copies give 1·C(k+3,3) + 9·C(k+2,3) + 57·C(k+1,3) + 5·C(k,3), the h\*-vector (1, 9, 57, 5).
  - `IsEhrhartCoeffs G` (count = Σ Gᵢkⁱ for all k) holds exactly for G = (1, −3, 3, 12).
- **The γᵢ.** `IsGamma G γ` means γᵢ ≠ 0 and `Σ Gᵢ sⁱ = ∏ (1 + s/γᵢ)` for all complex s. The file proves two things:
  - such γ exist: three roots, found with `Complex.exists_root`;
  - every such γ has Σ γᵢ² = 9/16.
- **Successive minima.** `succMin K i = sInf {λ > 0 : i ≤ dim span(λK ∩ ℤ³)}` is the paper's definition. The dimension of a set is taken as that of its linear span, which agrees with the affine dimension here because λP ∩ ℤ³ contains 0. The file proves λ₁ = 1/3 and λ₂ = λ₃ = 1, so Σ (λᵢ/2)² = 19/36 < 9/16.
- **Main theorems.** `HSW.problem_5_1_fails` collects all of the above. `HSW.problem_5_1_counterexample` states the failure of the inequality in one line.

The rest of the write-up is not in Lean: the family P\_c and the extension to every dimension n ≥ 3 by products with [−1,1]^m.

## Checks

- **`scripts/check_exact.py "[[1,0,0],[0,1,0],[1,1,9]]"`** computes everything independently of the formulas above, in exact arithmetic:
  - it builds integer facet inequalities from the convex hull;
  - it counts lattice points of kP for k = 0..4 (1, 13, 103, 343, 805);
  - it interpolates the Ehrhart polynomial (the degree-4 interpolant comes out cubic, as it must);
  - it computes the successive minima by sorting lattice points by gauge and adding independent ones greedily;
  - it evaluates both sides.

  It also confirms the closed forms for c = 2 to 14, 16 and 20, and a second example found by random search, conv{±(0,2,−2), ±(1,−2,−2), ±(1,1,2)}, with G = (56/3)k³ + 5k² − (11/3)k + 1, λ = (1/2, 1/2, 1) and Σ γ\_i² = 1457/3136 > 3/8.
- **`scripts/check_family.py`** lists the closed forms for c = 3 to 60.

## Earlier claims searched

- **Citing works.** The 62 OpenAlex citers of the Mathematika paper; the 31 on arXiv were searched in full text (the others are textbook chapters and papers on Minkowski problems). The closest, Henk–Henze–Hernández Cifre (arXiv:1405.4993, Corollary 4.4), extends only Theorem 1.2. Bey–Henk–Wills, *Notes on the roots of Ehrhart polynomials* (arXiv:math/0606089), and Henk's survey with Aliev, *Minkowski's successive minima in convex and discrete geometry* (arXiv:2304.00120), §5, were read. Neither mentions Problem 5.1; the survey restates only Theorem 1.2.
- **GitHub.** Issues, pull requests (paper id, authors, topic), README and code searches. Some number-geometry notes found there concern other questions.
- **Other searches.** OpenAlex and DataCite title searches.
- **Collections of AI-written results.** Several indexes of AI-written preprints and results (many Ehrhart titles, none on successive minima or this problem).

We found no answer.

## Files

- `scripts/check_exact.py` (needs numpy, scipy, sympy)
- `scripts/check_family.py`
- `lean/EhrhartSuccessiveMinima.lean` (Lean 4.36.0, Mathlib v4.36.0)
