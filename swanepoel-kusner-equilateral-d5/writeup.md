# Seven equidistant points in ℓ\_p^5: Swanepoel's missing case d = 5

**AI-assisted proof (Claude)**

## The question

For 1 < p < ∞ let ℓ\_p^d be R^d with the norm ‖x‖\_p = (Σ|x\_i|^p)^{1/p}, and let e(ℓ\_p^d) be the largest number of points of ℓ\_p^d with all pairwise distances equal. The standard simplex gives e(ℓ\_p^d) ≥ d + 1, and Kusner (1983) asked whether e(ℓ\_p^d) = d + 1 for all 1 < p < ∞.

K. J. Swanepoel, "A problem of Kusner on equilateral sets", Arch. Math. 83 (2004) 164–170, arXiv math/0309317, showed that e(ℓ\_p^d) > d + 1 can happen for 1 < p < 2 in large dimension (his Theorem 2), and in dimension 4 for 1 < p ≤ log(5/2)/log 2 (his Theorem 3: six points in ℓ\_p^4). Then he wrote (page 2):

> "The smallest dimension for which Theorem 2 gives an example of e(ℓ\_p^d) > d + 1 is d = 6. With a slightly modified construction we also give examples for d = 4. However, we have no examples for d = 3 or d = 5."

His survey "Equilateral sets in finite-dimensional normed spaces" (arXiv math/0406264, Section 3.2) gives the same picture.

## The answer for d = 5

**Theorem.** Let p\* = 1.42837 97490 67512 46730 27340 54805 47... be the unique root in [4/3, 3/2] of

  G(p) = 1 + ((2^p − 3/2)^{1/p} + (2^p − 5/2)^{1/p})^p − 2^p.

With m = 2^{−1/p\*}, ρ = (2^{p\*} − 3/2)^{1/p\*} and b = (2^{p\*} − 5/2)^{1/p\*}, the seven points

  A1 = (m, m, m, 0, 0),  A2 = (m, −m, −m, 0, 0),  A3 = (−m, −m, m, 0, 0),  A4 = (−m, m, −m, 0, 0),
  C1 = (0, 0, 0, 0, ρ),  C2 = (0, 0, 0, 1, −b),  C3 = (0, 0, 0, −1, −b)

are pairwise at ℓ\_{p\*} distance 2. Hence e(ℓ\_{p\*}^5) ≥ 7 > 5 + 1.

**Theorem (family).** e(ℓ\_p^5) ≥ 7 for every p in (1, log₂(5/2)] (by hand, below), and for every p in [log₂(5/2), p\* − 10⁻⁸] (by hand plus an interval-arithmetic sign check of one explicit function). Since G'(p\*) > 0, the small gap below p\* is also covered numerically.

The construction is the direct sum of a regular tetrahedron in R³ (four cube vertices, the configuration Swanepoel's survey also uses) and an equilateral triangle in R² (symmetric about the last axis), tuned so that the cross distances match.

## Proof of the first theorem

Write D(x, y) = Σ\_i |x\_i − y\_i|^p with p = p\*. We need D = 2^p for all 21 pairs. Note m^p = 1/2, (2m)^p = 2^p/2, ρ^p = 2^p − 3/2, b^p = 2^p − 5/2 (both bases are positive because 2^{4/3} > 5/2).

- Two of the A's differ by ±2m in exactly two coordinates: D = 2·2^p/2 = 2^p.
- A\_i and C1: D = 3m^p + ρ^p = 3/2 + 2^p − 3/2 = 2^p.
- A\_i and C2 or C3: D = 3m^p + 1 + b^p = 3/2 + 1 + 2^p − 5/2 = 2^p.
- C2 and C3: D = 2^p.
- C1 and C2 or C3: D = 1 + (ρ + b)^p, and G(p) = 0 says exactly 1 + (ρ + b)^p = 2^p.

G is continuous on [4/3, 3/2], G(4/3) ≈ −0.43 < 0 and G(3/2) ≈ 0.36 > 0, so a root exists; the numerics give p\* above (simple root, G'(p\*) ≈ 4.68). ∎

## Proof of the family

Generalise the four A's. For θ ∈ [0, π/4] put u = (cos θ, sin θ)/N and v = (−sin θ, cos θ)/N, N the ℓ\_p norm of (cos θ, sin θ). Then u, v are unit vectors of ℓ\_p^2, and u + v = (a − c, a + c)/N, u − v = (a + c, c − a)/N have the same norm λ. As θ runs from 0 to π/4, λ^p runs continuously from 2 to 2^{p−1}. (This is Swanepoel's Lemma 1, whose proof the paper omits; rotation by 90° makes it explicit.)

Points: A\_± = (μ, ±u, 0, 0), B\_± = (−μ, ±v, 0, 0) with μ^p = 1 − (λ/2)^p, and C1 = (0, 0, 0, 0, ρ), C2,3 = (0, 0, 0, ±1, −b) with ρ^p = 2^p − 2 + (λ/2)^p and b^p = ρ^p − 1. The checks are as before: A\_+A\_− and B\_+B\_− give 2^p‖u‖^p = 2^p; A B pairs give (2μ)^p + λ^p = 2^p; A,B with C1 give μ^p + 1 + ρ^p = 2^p; with C2,3 give μ^p + 1 + 1 + b^p = 2^p; C2C3 gives 2^p. The one remaining condition is

  g(p, λ) := 1 + (ρ + b)^p − 2^p = 0, with ρ ≥ 1.

(The first theorem is the case θ = π/4: then μ = m, u = (m, m), v = (−m, m), and B\_± are the points A3, A4.)

ρ^p increases with λ^p, so g is continuous and increasing in λ^p wherever ρ ≥ 1.

*Top end, λ^p = 2.* Then ρ^p = R := 2^p − 2 + 2^{1−p} ≥ 1 (with x = 2^p ∈ (2, 4), x − 3 + 2/x = (x − 1)(x − 2)/x > 0), and by superadditivity of t ↦ t^p, (ρ + b)^p ≥ ρ^p + b^p = 2R − 1. So 1 + (ρ + b)^p − 2^p ≥ 2R − 2^p = (x − 2)²/x > 0.

*Case 1 < p ≤ log₂(5/2).* Take λ^p = 2^p(3 − 2^p). It lies in [2^{p−1}, 2]: the lower bound is 2^p ≤ 5/2, and 2 − x(3 − x) = (x − 1)(x − 2) ≥ 0. There ρ = 1, b = 0 and g = 2 − 2^p < 0. By continuity g vanishes at some λ^p between this value and 2, where ρ ≥ 1.

*Case log₂(5/2) ≤ p ≤ p\* − 10⁻⁸.* At the lower end λ^p = 2^{p−1} we have ρ^p = 2^p − 3/2 ≥ 1 and g = G(p). check.py certifies G < 0 on this range by interval arithmetic (24 boxes, mpmath iv), and continuity gives a root λ again.

For each sample p ∈ {1.02, 1.1, 1.2, 1.3, 1.38, 1.42}, check.py builds the seven points and finds all 21 distances equal to 2 within 10⁻⁶⁰.

## What stays open

- **d = 3** (five points in ℓ\_p^3) is still open. The same idea (equilateral triangle in ℓ\_p^2 plus a pair on a perpendicular line) would need an equilateral triangle in ℓ\_p^2 with circumradius/side = (1 − 2^{−p})^{1/p}, but numerically that ratio for equilateral triangles in ℓ\_p^2 stays near 0.51–0.57, below the needed 0.53–0.81 for every 1 < p < 2. Random numerical searches for five points in ℓ\_p^3 also fail.
- For d = 5 we have no example with p > p\*; local searches failed at p = 1.5 and 1.7.
- Swanepoel's second question in the paper (2^{1/p}-equilateral sets of d + 1 unit vectors in ℓ\_p^d for d = 4, 5, 6) is not addressed here.

## Earlier claims

No earlier claim found. Checked: the 28 citing works listed by OpenAlex for the journal version (W2061865729), including the 2026 papers on Kusner's conjecture for p > 2 and p = 1 (arXiv 2606.03987, 2608.14013, 2609.14794, 2610.13983, 2612.20038; all about p ≥ 2, p = 1 or large dimension), the Zenodo certificate deposit 23462742 (all p ≥ 5), and Swanepoel's survey math/0406264; GitHub issues, code and READMEs (Kusner claims found there concern ℓ\_1 only); DataCite; and indexes of AI-written preprints and results. The Lean project Lepsvera/equilateral-sets-lp (December 2026) proves the growth law of e(ℓ\_p^n) as n → ∞ and exact values for p = 2, 4, ∞; it does not treat d = 5.

## Lean

`lean/SwanepoelKusnerD5.lean` (436 lines, Lean 4.36.0 + Mathlib; compiles cleanly against Mathlib in under a minute, standard axioms only: propext, Classical.choice, Quot.sound; no native\_decide).

- `KusnerEq.swanepoel_d5`: there is p with 1 < p < 2 and f : Fin 7 → PiLp (ENNReal.ofReal p) (Fin 5 → ℝ) with dist (f i) (f j) = 2 for all i ≠ j. PiLp is Mathlib's ℓ\_p product, whose distance is (Σ|x\_i − y\_i|^p)^{1/p}, the paper's norm.
- `KusnerEq.swanepoel_d5_card`: the same as a Finset of cardinality 7.
- The exponent comes from the intermediate value theorem applied to G on [4/3, 3/2] (`exists_root`), with the sign checks G(4/3) < 0, G(3/2) > 0 proved by rational bounds on rpow (powers compared after raising to integer powers).
- The family over (1, p\*] is proved by hand only.

Files: writeup.md, check.py, lean/.
