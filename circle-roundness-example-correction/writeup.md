# Correction to a roundness example for four points on the circle

**AI-assisted proof (Claude)**

## The source

I. Doust and A. Weston, *Roundness and generalized roundness of subsets of S¹*, arXiv:2612.22029v1 (14 December 2026), Example 4.5.

Setting: S¹ = [0,2) with the arc-length metric δ, so antipodal points are at distance 1. (X, δ) has **roundness p** if, for all a₁, a₂, b₁, b₂ ∈ X (repeats allowed),

  δ(a₁,a₂)^p + δ(b₁,b₂)^p ≤ Σ\_{i,j} δ(a\_i,b\_j)^p   (their (2.1)),

and r(X) is the set of such p.

For X\_t = {t, 55/109, 163/109, 2 − t}, Example 4.5 makes three statements:

1. Enflo's example is X\_{45/109}, with r = [0, a] ∪ [b, c] where a ≈ 1.922733, b ≈ 3.447806 and c ≈ 3.496972. This is correct.
2. "Tweaking", X\_{50/109} has r = [0, a] ∪ [b, c] with a ≈ 1.424057, b ≈ 14.6393724217002472972 and c ≈ 14.6393724217002473066. The paper lists only the inequalities 2·105^p ≤ 2·5^p + 108^p + 100^p and 100^p + 108^p ≤ 2·5^p + 2·105^p (up to a stray constant). The paper prints the tweaked set as {45, 55, 163, 173}/109, the same set as Enflo's, but the inequalities it lists are those of {50, 55, 163, 168}/109 = X\_{50/109}, so we read the tweak as that set.
3. "It appears that as t → 53/109, the upper interval gets narrower and narrower and moves off to ∞, while the lower interval goes to [0, 1]. This does not currently have a rigorous proof."

## Result

**Statement 2 is false.** X\_{50/109} has no roundness p for any p ≥ 14.5 (Lean). So r(X\_{50/109}) contains no part of [b, c], and in fact r(X\_{50/109}) = [0, 1.424057…] is an interval.

**Statement 3 is false in both parts.**
- For every t ∈ [50/109, 53/109], X\_t has no roundness p for any p ≥ 40 (Lean). So no upper interval of r(X\_t) moves off to ∞.
- More precisely (by hand, with exact numerics), r(X\_t) is disconnected only for t < t\* ≈ 0.4577157 (109t\* ≈ 49.89101). For t\* < t < 53/109 it is a single interval [0, a(t)].
- Further result (by hand, not in Lean): a(t) → a\* = 1.1410223965…, the unique positive root of 108^p = 106^p + 2^{p+1}. So the lower interval tends to [0, 1.14102…], not to [0, 1].

**What goes wrong.** The missed condition is the degenerate choice a₁ = t, a₂ = 163/109 and b₁ = b₂ = 2 − t, which gives

  (55/109 + t)^p ≤ 2(2t)^p + 2(55/109 − t)^p.

For t = 50/109 this reads 105^p ≤ 2·100^p + 2·5^p, and it fails for every p > 14.20670 (since 1.05^p > 2 + 2·0.05^p). That threshold is below b ≈ 14.63937. For Enflo's original t = 45/109 the same condition fails only beyond 6.5788, above c, so statement 1 stands.

## Details (by hand)

Write τ = 109t ∈ [45, 53) and work in units of 1/109. The distances are:
- ab = cd = u = 55 − τ
- bc = m = 108
- ad = w = 2τ
- ac = bd = e = 55 + τ

Listing all 256 choices of (a₁, a₂, b₁, b₂) and cancelling common terms (`list_conditions.py`) leaves nine conditions. Five of them always hold because m ≥ e > w > u. The other four are:

- C2: e^p ≤ 2w^p + 2u^p
- C3: 2e^p ≤ m^p + w^p + 2u^p
- C4: m^p ≤ 2e^p + 2u^p
- C5: m^p + w^p ≤ 2e^p + 2u^p

The paper's two inequalities are C3 and C5. Together they say |m^p + w^p − 2e^p| ≤ 2u^p. Besides the interval [0, a], this holds on a tiny window around the root p₀(τ) of m^p + w^p = 2e^p, and p₀ → ∞ as τ → 53. But C2 holds only for p ≤ q₂(τ), and q₂(τ) stays bounded: it is about 14.207 at τ = 50 and below 37.1 for every τ ≤ 53 (it tends to 37.08 as τ → 53). The window survives exactly when b(τ) < q₂(τ), which is when τ < τ\* ≈ 49.89101 (`check_family_roots.py`).

Values of (p₀, q₂): τ = 45: (3.474, 6.579); 47: (5.197, 8.486); 49: (9.507, 11.665); 50: (14.639, 14.207); 52: (65.94, 24.37); 52.9: (748.3, 35.27).

The lower limit: at τ = 53, C3 reads 108^p ≤ 106^p + 2·2^p. Divided by 108^p, the right side (106/108)^p + 2(2/108)^p is strictly decreasing, so there is a single root a\* = 1.14102. C2, C4 and C5 hold on [0, 2] there with room to spare. By uniform convergence on compact p-sets, a(τ) → a\*. The brute-force check over all quadruples (`check_roundness_bruteforce.py`) gives lower endpoints 1.16 (τ = 52.9) and 1.15 (τ = 52.99, 53) on a 0.01 grid.

## Lean

`lean/CircleRoundness.lean` (Mathlib v4.36.0, 104 lines, standard axioms only, no `sorry`, no `native_decide`). It uses the paper's definitions: δ(x,y) = min(|x−y|, 2−|x−y|) on [0,2), and roundness p as in (2.1) with real powers.

- `CircleRound.tweak_no_roundness`: for X = {50,55,163,168}/109 and every real p ≥ 29/2, X does not have roundness p.
- `CircleRound.fam_no_roundness`: for 50/109 ≤ t ≤ 53/109 and every real p ≥ 40, X\_t does not have roundness p.

The exact shape r(X\_{50/109}) = [0, a], the threshold t\*, and the limit a\* are by hand with high-precision numerics, not in Lean.

## Notes

- Earlier claims: none found. Searched GitHub issues and code by arXiv id, and by "generalized roundness" and author names. The only code hits are RSS digests and a paper (oamd-org OAMD-2026-0054) that cites this example for an unrelated point. The paper is two weeks old and has no citers yet.
- This corrects an example and a remark, not a theorem. The paper's theorems (every p ≥ 1 is ℘(X) and the maximal roundness of some X ⊆ S¹) are not affected.
