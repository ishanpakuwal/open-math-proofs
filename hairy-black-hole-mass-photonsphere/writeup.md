# The 50% hair mass bound does not follow from the assumptions of Hod's photonsphere paper

**AI-assisted proof (Claude)**

**Source.** S. Hod, *Hairy black holes and null circular geodesics*, arXiv:1112.3286, Phys. Rev. D 84, 124030 (2011). After proving that hair must extend beyond the null circular orbit (photonsphere) r_γ, the paper conjectures, eq. (31), that genuine hairy black holes always satisfy

> m⁺_hair / m⁻_hair ≥ 1, so "the region above the photonsphere always contain at least 50% of the total hair's mass".

Here m⁺ = M − m(r_γ) is the hair mass above the photonsphere and m⁻ = m(r_γ) − m(r_H) the hair mass between the horizon and the photonsphere.

**Result.** The bound does not follow from the paper's assumptions, and no positive constant can replace 1. For every ε > 0 there is a smooth, static, spherically symmetric, asymptotically flat black hole with a non-degenerate horizon that satisfies the Einstein equations and all the paper's conditions, has exactly one photonsphere, and has m⁺ ≤ ε m⁻.

**What this does and does not say.** This is a mathematical statement about the class of black holes the paper defines by its equations and energy conditions. The matter is given by its density and pressures, not by a named field theory. So the conjecture is false for that class; it may still hold in particular theories, such as the Yang–Mills, Skyrme, Proca and Higgs models the paper tested numerically.

## Setting

The metric is ds² = −e^{−2δ} μ dt² + μ⁻¹ dr² + r² dΩ², with μ = 1 − 2m(r)/r. The matter has density ρ, radial pressure p, tangential pressure p_T, and T = −ρ + p + 2p_T. The equations are (4), (5) and (8) of the paper:

- μ′ = −8πrρ + (1 − μ)/r
- δ′ = −4πr(ρ + p)/μ
- p′ = [(3μ − 1 − 8πr²p)(ρ + p) + 2μT − 8μp] / (2μr)

The conditions are: (1) ρ ≥ 0 bounds the pressures, (2) T ≤ 0, (3) r⁴ρ → 0. Our examples have ρ > 0 everywhere from the horizon outwards, |p| ≤ ρ and |p_T| ≤ ρ. The photonsphere is where 3μ − 1 − 8πr²p = 0.

## Idea

Equation (9) of the paper says how P = r⁴p changes when mass is added: the source term has the factor 3μ − 1 − 8πr²p, which vanishes at the photonsphere. So a thin shell of mass D placed *just below* the photonsphere of a Schwarzschild black hole produces only a pressure of order D², not D. Beyond the photonsphere the matter only has to bring P back to 0, which costs a mass of order D². Hence m⁺/m⁻ is of order D.

## The example

Take r_H = 2 and 0 < D ≤ 1/1000. Let s(r) be a smooth step equal to 0 for r ≤ 3 − D and to 1 for r ≥ 3. Put

- q(r) = 600 s/r³ + (1 − s)/(2r)
- m(r) = 1 + D s(r) + D² ∫₂^r q
- 4πr²ρ = m′ = D s′ + D² q
- −4πr⁴p = h(r) = D² [ s · 150r/(r² + 16) + (1 − s)·r/2 ]

Then δ comes from (5) with δ(∞) = 0, and p_T from (8). For r < 3 − D the matter is very weak and has p = −ρ, so there is hair right down to the horizon. There P = r⁴p is strictly decreasing, also at the horizon itself, as the paper's eq. (14) states. (That strict inequality is not a consequence of the paper's assumptions; the example satisfies it anyway.)

Write g = 4πr²(ρ + p) = D s′ + D² s j with j = 600/r³ − 150/(r(r² + 16)), so 450/r³ ≤ j ≤ 600/r³. Write N = 3μ − 1 − 8πr²p = 3μ − 1 + 2h/r². Since ∫₂^r q ≤ 76, the mass satisfies 1 + D s ≤ m ≤ 1 + 1.1 D.

**T ≤ 0.** The conservation equation gives 4πr³T = −(h′ + (r/2μ) N g), so we need h′ + (r/2μ)Ng ≥ 0.

- For r ≤ 3 − D: g = 0 and h′ = D²/2 > 0, so T < 0.
- For 3 − D ≤ r ≤ 3.5: here (r/2μ)N ≥ −14D. Also h′ ≥ D²(16.1 s′ + 0.6 s), and 14D·g ≤ 14D² s′ + 420 D³ s, which is smaller as D ≤ 1/1000.
- For r ≥ 3.5: here s = 1 and (r/2μ)N ≥ r − 3.01, so it is enough that 150(16 − r²)/(r² + 16)² + 450(r − 3.01)/r³ ≥ 0. This is clear for r ≤ 4. For r ≥ 4 it follows from 3(r − 3.01)(r² + 16) ≥ r³.

**Pressures.** g ≥ 0 and p ≤ 0 give |p| ≤ ρ. T ≤ 0 gives p_T ≤ ρ. For p_T ≥ −ρ one needs h′/r + Ng/(2μ) ≤ 3m′ + h/r². This holds because N ≤ 3μ (as 2h/r² ≤ 1) and h′/r ≤ (3/2)m′.

**One photonsphere.** For 2 < r ≤ 3, rN = 2r − 6m + 2h/r ≤ −2(3 − r) − 6Ds + 19D² < 0. This uses s ≥ 1/2 when 3 − r ≤ D/2. For r ≥ 3 the function rN has derivative at least 2 − 4000D² > 0, and it is positive at r = 4. So N has exactly one zero r_γ, and 3 < r_γ < 4.

**Masses.** m⁻ = m(r_γ) − 1 ≥ D, and m⁺ = D² ∫_{r_γ}^∞ q ≤ 76 D². So m⁺/m⁻ ≤ 76 D, which is as small as we like. ∎

Numerically (`check.py`): at D = 0.001, m⁺/m⁻ = 0.033; at D = 0.0001, 0.0033.

## Lean

`lean/HairMass.lean` (Lean 4.36.0, Mathlib v4.36.0) proves the whole statement, with nothing assumed. Only the standard axioms propext, Classical.choice and Quot.sound are used.

- `HairyBlackHole`: the definition, listing the equations and every condition above, with smoothness up to and across the horizon.
- `IsPhotonsphere`: critical points of e^{−2δ}μ/r² outside the horizon, the usual condition for a circular light orbit.
- `hair_below_photonsphere`: the result for every ε > 0.
- `hodConjecture_false`: the 50% conjecture fails for this class.

Conservation is taken in the form (8) printed in the paper; Lean does not rederive the field equations from the metric.

## Earlier work

- Myung and Moon (arXiv:1201.1173) found the bound holds numerically for Einstein–Born–Infeld black holes.
- Peng (arXiv:1807.06257) found violations with a negative cosmological constant, and none in the asymptotically flat or de Sitter Einstein–Born–Infeld case.
- Peng (arXiv:1808.07988) already found numerical violations, with m⁺/m⁻ down to about 0.72, for an asymptotically flat charged black hole in a *noncommutative* Einstein–Born–Infeld model. That model has −g_tt g_rr = 1, so p = −ρ, and a charge. It is outside the paper's assumptions: when p = −ρ, eq. (9) reads P′ = r³T, so T ≤ 0 makes r⁴ρ non-decreasing, which contradicts r⁴ρ → 0.
- Hod's theorem that hair extends beyond the photonsphere is not affected, and the examples obey it.

- The public idea list [andrew-scorchsoft/physics, entry T06-27](https://github.com/andrew-scorchsoft/physics/blob/main/explorations/thousand-directions/territories/T06.md#t06-27) (repository created on 26 December 2026) already names, as a claim to test, that this conjecture is false. It proposes matter with p = −ρ, a dense thin layer near the horizon and a Reissner–Nordström tail, with a ratio below 0.9. It gives no proof, and it notes that such a tail falls off like 1/r⁴, which Hod's condition (3) excludes. The idea that the conjecture is false is therefore not ours.

What this note adds is a proved counterexample that meets every stated assumption, with a ratio as small as one likes. The search for earlier claims covered GitHub issues, READMEs and result lists, and DataCite and Zenodo records. We also read the titles of all 123 papers OpenAlex lists as citing Hod's paper and text-searched 87 of them. Among these, only Peng's two papers above report violations.
