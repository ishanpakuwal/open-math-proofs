# Quadratic growth does not imply subregularity of the subdifferential, even for C¹ semialgebraic functions

**AI-assisted proof (Claude)**

**Source.** D. Drusvyatskiy and A. D. Ioffe, "Quadratic growth and critical point stability of semi-algebraic functions", Math. Program. 153 (2015) 635–653; arXiv 1309.1446, Remark 3.4. For a strong (isolated) local minimizer, their Theorem 3.1 shows that quadratic growth is equivalent to strong metric subregularity of ∂f, for semialgebraic, subdifferentially continuous f. Remark 3.4 asks about the analogue at a minimizer that need not be isolated. There the two conditions are

- (QG) f(x) ≥ f(x̄) + (α/2) d(x, (∂f)⁻¹(0))² for all x ∈ B_ε(x̄);
- (SR) d(x, (∂f)⁻¹(0)) ≤ κ d(0, ∂f(x)) for all x ∈ B_δ(x̄).

The authors show (SR) ⇒ (QG) at a minimizer (Section 4), and write: "In line with Theorem 3.1, we conjecture that the converse holds for semialgebraic functions."

**Result.** The converse fails, even for a function with locally Lipschitz gradient. Here is a C^{1,1} semialgebraic function on R² that satisfies (QG) at x̄ = 0 but not (SR). One step more smoothness is impossible: for C² semialgebraic functions the conjecture is true, by a theorem of Rebjock and Boumal (see "Where this sits" below).

**Earlier work, read before claiming anything.** A nonsmooth counterexample to the conjecture as worded is already in the literature, though it is not presented as one. C. Josz and W. Ouyang, "Computing Kurdyka–Łojasiewicz exponents via composition and symmetry" (arXiv 2602.22553, Feb 2026), Appendix "Counterexamples", first example: f(x,y) = y² + (x²y − 2y²)₊ = max(y², x²y − y²). It is semialgebraic and a maximum of two smooth functions, hence lower-C², so prox-regular and subdifferentially continuous (Rockafellar–Wets 10.33, 13.33). Its critical set is {y = 0} (we checked: on the kink x² = 2y > 0 the two gradients (0, 2y) and (2xy, 0) have no convex combination equal to 0), f ≥ y² gives (QG), and along x² = 2y + y² they show |∇f| = O(y^{3/2}) while the distance to {y = 0} is y, so (SR) fails. Josz–Ouyang use it to show that quadratic growth does not give KL exponent 1/2 for Lipschitz semialgebraic functions; they do not mention Drusvyatskiy–Ioffe. What is new here is therefore only the smoothness: our example is C^{1,1}, which closes the gap to the C² case where the conjecture holds. An even simpler example, discontinuous, appears in Y. Liu and S. Pan, "Subregularity of subdifferential mappings relative to the critical set and KL property of exponent 1/2" (arXiv 1812.00558), in the remark after their proposition on KL exponent 1/2 in Section 3.2: f(x) = x⁴ for x ≠ 0 and f(0) = −1 is semialgebraic, has quadratic growth at 0, and ∂f is not subregular there. It is not continuous, hence not subdifferentially continuous, so it lies outside the setting of Drusvyatskiy–Ioffe's Theorem 3.1, and Liu–Pan do not relate it to the conjecture.

## The example

Let a(x,y) = y² and b(x,y) = (y − x²)², and define

  g = ab/(a + b) on R² \ {0}, g(0) = 0.

So g is the "harmonic mean" of the squared distances to the line y = 0 and to the parabola y = x². Then:

1. **Regularity.** g is semialgebraic, and 0 ≤ g ≤ min(a, b) ≤ y² ≤ |p|². Away from 0,
   ∇g = (b²∇a + a²∇b)/(a + b)².
   The weights b²/(a+b)² and a²/(a+b)² lie in [0, 1], and ∇a, ∇b → 0 at the origin. So ∇g extends continuously by ∇g(0) = 0, and g is differentiable at 0 because g ≤ |p|². Hence g is C¹, thus subdifferentially continuous, with ∂g = {∇g}. The origin is a global minimizer, with g(0) = 0.

   **∇g is locally Lipschitz (g is C^{1,1}), but g is not C².** g is real-analytic off the origin (a + b > 0 there) and weighted-homogeneous: g(λx, λ²y) = λ⁴ g(x, y). Differentiating, ∂ₓₓg(λx, λ²y) = λ² ∂ₓₓg(x, y), ∂ₓᵧg(λx, λ²y) = λ ∂ₓᵧg(x, y) and ∂ᵧᵧg(λx, λ²y) = ∂ᵧᵧg(x, y). The curve ρ(x, y) := (x⁴ + y²)^{1/4} = 1 is compact and misses the origin, so the Hessian is bounded there, say by M; by the scaling, ‖∇²g‖ ≤ M(1 + ρ)² on R² \ {0}, which is bounded on every bounded set. A segment meets the origin at most once and ∇g is continuous, so integrating the Hessian along segments gives ‖∇g(p) − ∇g(q)‖ ≤ M(1 + R)²|p − q| for p, q in the ball of radius R (ρ ≤ |p|^{1/2}+|p| ≤ 1+R there after enlarging M). Numerically the Lipschitz constant near 0 is about 3.01. g is not C²: on x = 0, g = y²/2, so ∂ᵧᵧg = 1; on y = 0 with x ≠ 0, writing g = x⁴h(y/x²) with h(c) = c²(c−1)²/(c² + (c−1)²) gives ∂ᵧᵧg(x, 0) = h''(0) = 2. So the Hessian has no limit at 0.

2. **Critical set.** (∂g)⁻¹(0) = Z := {y = 0} ∪ {y = x²}.
   On Z one of a, b vanishes together with its gradient (∇a = (0, 2y), ∇b = 2(y − x²)(−2x, 1)), so ∇g = 0 there. Off Z both a and b are positive. ∇g = 0 would then need ∇a and ∇b to be negatively parallel. The first component of ∇a is 0, so this forces x = 0. But at x = 0, ∇a = ∇b = (0, 2y) point the same way and are nonzero. So there are no other critical points.

3. **(QG) holds with α = 1.** If a ≤ b, then g = a·b/(a+b) ≥ a/2; if b ≤ a, then g ≥ b/2. So g ≥ min(a, b)/2. Also d(p, Z) ≤ |y| = √a and d(p, Z) ≤ d(p, parabola) ≤ |y − x²| = √b (vertical segment). Hence g(p) ≥ d(p, Z)²/2 = g(0) + ½ d(p, Z)² for every p ∈ R².

4. **(SR) fails.** Take p_t = (t, t²/2), t > 0 small. Here a = b = t⁴/4, so
   ∇g(p_t) = (∇a + ∇b)/4 = ((0, t²) + (2t³, −t²))/4 = (t³/2, 0), hence |∇g(p_t)| = t³/2.
   Distance to Z. The distance to {y = 0} is t²/2. For a parabola point (s, s²): if |s − t| ≥ t²/8, the distance is ≥ t²/8. If |s − t| < t²/8 with t ≤ 1/4, then s ≥ t − t²/8 > 0 and s² ≥ t² − t³/4 ≥ 15t²/16, so s² − t²/2 ≥ 7t²/16 > t²/8. Hence d(p_t, Z) ≥ t²/8.
   So d(0, ∂g(p_t)) / d(p_t, Z) ≤ (t³/2)/(t²/8) = 4t → 0. No κ works in (SR) on any neighbourhood of 0.

So at the (non-isolated) minimizer 0 of the C¹ semialgebraic function g, quadratic growth relative to the critical set holds, while metric subregularity of ∂g = ∇g at (0, 0) fails. ∎

## Remarks

- Mechanism: two branches of minimizers meet tangentially at x̄. On the "ridge" y = x²/2 between them, the gradients of the two squared distances nearly cancel, so |∇g| is of order t·dist. Their Theorem 3.1 avoids this because an isolated minimizer has no such branches.
- Equivalently, g has quadratic growth but fails the Kurdyka–Łojasiewicz inequality with exponent 1/2 at 0. Along p_t, g = t⁴/8 while |∇g| = t³/2, so |∇g| ≈ g^{3/4}.
- Numerics (mpmath, 40 digits) for t = 0.1, 0.01, 0.001: |∇g(p_t)|/d(p_t, Z) = 0.102, 0.0100, 0.00100.
- The conjecture's hypotheses all hold: g is semialgebraic and subdifferentially continuous, and 0 is a minimizer.
- The Lean file proves C¹; the C^{1,1} and not-C² statements above are by hand.

## Lean

`lean/QuadraticGrowth.lean` (Lean 4.36, Mathlib v4.36; namespace `QGS`) proves everything above, with standard axioms only (`#print axioms QGS.main`: propext, Classical.choice, Quot.sound; no sorry). It works in `EuclideanSpace ℝ (Fin 2)`, so distances are Euclidean, and it uses Mathlib's `fderiv`, `gradient` and `Metric.infDist`.
- `g_contDiff : ContDiff ℝ 1 g`. Proved from an explicit derivative `D`, continuous everywhere, including at the origin.
- `graph_semialgebraic`: z = g(x,y) ⟺ [z(y² + (y−x²)²) = y²(y−x²)² and (x,y) ≠ 0] or [x = y = 0 and z = 0]. This is the concrete semialgebraicity statement; Mathlib has no general notion of semialgebraic set.
- `S_eq`: the critical set S = {p | fderiv ℝ g p = 0} equals Z = {y = 0} ∪ {y = x²}.
- `quadratic_growth`: g p ≥ g 0 + ½ infDist(p, S)² for every p.
- `not_subregular`: ¬ ∃ κ δ, 0 < δ ∧ ∀ p, ‖p‖ < δ → infDist(p, S) ≤ κ ‖∇g(p)‖.
- `main` bundles these, together with the fact that 0 is a global minimizer.

Because g is C¹, its limiting (and Fréchet and Clarke) subdifferential at every point is {∇g(p)}. That standard fact is not formalised, but it is why conditions (QG) and (SR) with ∂g are exactly the statements proved with ∇g.

## Where this sits

- **C² semialgebraic f: the conjecture is TRUE.** Rebjock and Boumal, "Fast convergence to non-isolated minima: four equivalent conditions for C² functions" (Math. Program. 2024; arXiv 2303.00096), Proposition "QG ⇒ EB" (label prop:grad-dist-bounds): if f is C² and f(x) − f* ≥ (μ/2) d(x, S)² near x̄, where S is the set of local minima with value f* = f(x̄), then for every λ < μ, λ d(x, S) ≤ ‖∇f(x)‖ near x̄. To use it with the critical set Z = (∇f)⁻¹(0) in place of S:
  1. (QG) relative to Z gives f ≥ f* on a ball B(x̄, ε).
  2. A C¹ semialgebraic function has finitely many critical values (semialgebraic Morse–Sard theorem). So by continuity there is r ≤ ε with f(z) = f* for every z ∈ Z ∩ B(x̄, r).
  3. Each such z is a local minimizer (by step 1), so Z ∩ B(x̄, r) ⊂ S; and S ⊂ Z because local minimizers of a C¹ function are critical. Hence Z and S agree on B(x̄, r).
  4. For x ∈ B(x̄, r/2), d(x, Z) ≤ |x − x̄| < r/2, so nearest points lie in B(x̄, r) and d(x, Z) = d(x, S). Thus (QG) holds relative to S, the proposition gives λ d(x, S) ≤ ‖∇f(x)‖, and this is (SR) with κ = 1/λ.
  So no C², C^∞, analytic or polynomial counterexample exists.
- **C¹ f, not semialgebraic.** The same paper's remark after that proposition (label remark:qg-implies-eb-c1) gives f(x) = 2x² + x² sin(1/√|x|), which is C¹ with f ≥ x² but has local minima arbitrarily close to 0 with value > 0, so the error bound fails there. It oscillates, so it is not semialgebraic, and it fails through extra critical points above the minimum value; it does not bear on the conjecture, which is stated for semialgebraic f. (Drusvyatskiy–Ioffe's own Example 3.3, 2x² + ½x² sin(1/x), plays the same role for isolated minimizers.)
- **Lipschitz (lower-C²) semialgebraic f:** the Josz–Ouyang example above is a counterexample.
- **C^{1,1} semialgebraic f:** the example here is a counterexample. This is as smooth as a counterexample can be, given the C² result.
- **Convex f:** (QG) ⟺ (SR) (Aragón Artacho–Geoffroy, J. Convex Anal. 2008).
- **Weakly convex f:** Liao–Ding–Zheng (J. Global Optim. 2026; arXiv 2312.16775), Proposition "QG-EB-PL": for ρ-weakly convex f, (QG) with constant μ > ρ implies the error bound. Our g is weakly convex near 0 (C^{1,1}), with no contradiction: numerically the smallest Hessian eigenvalue near 0 is about −3, so ρ ≈ 3, while the growth constant is at most about 1.

## Claims search (1 Jan 2027)

- OpenAlex: 41 citers of the journal version listed by title. Read for this question: Liu–Pan 1812.00558 (subregularity relative to the critical set vs KL 1/2; credited above for its discontinuous example) and Domínguez Corella–Lê 2409.01833 (growth vs subregularity; cites Theorem 3.1 only).
- OpenAlex: all 73 citers of Rebjock–Boumal (W4402640195) listed by title. Sources grepped for the nearest ones: Josz–Ouyang 2602.22553 (has the nonsmooth example credited above), 2605.02754 (C¹ partial smoothness), 2611.17745 (PL retrospective) and 2512.05285 (PL vs strong convexity for C²): none states a C¹ or C^{1,1} semialgebraic example, and none mentions Drusvyatskiy–Ioffe's Remark 3.4. Also read: Liao–Ding–Zheng 2312.16775 (cited above; no such example). The rest were judged off-topic by title.
- No match in GitHub code/issue searches for the arXiv id, in the usual claimant READMEs (omar7550, MathNotSlop, 12fn, kolinhuang0427, Toolbloxindex), in He's index, in OpenAlex title search, or in web searches of the conjecture's wording.
