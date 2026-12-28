# The closed case of the black hole formation time conjecture is false

**AI-assisted proof (Claude)**

A mathematical statement about a model from general relativity, not a claim about real black holes.

## The conjecture

H. Khodabakhshi, H. Lü and F. Shojai, *Gravitational collapse: Generalizing Oppenheimer–Snyder and a conjecture on horizon formation time*, arXiv:2506.03702, Phys. Rev. D 112, 124057 (2025).

A homogeneous star collapses into a static black hole with metric function f(r) = 1 − 2m(r)/r and horizon R₊. The interior is a flat (k = 0) or closed (k = 1) Friedmann universe. ΔT is the proper time, on the star's surface, from the birth of the event horizon at the centre until the surface crosses R₊, for the smallest starting radius for which the horizon is not already there. The paper conjectures that among asymptotically flat black holes of the same mass M, Schwarzschild has the largest ΔT:

* k = 0, eq. (85): ΔT ≤ 19M/6.
* k = 1, star released from rest, eq. (90): ΔT ≤ 2.268·(2M) ≈ 4.536 M.

For k = 1 with the star released from rest at R_m, the paper's equations (87) and (88) are

    ∫ from R₊ to R_m of sqrt( f(R_m) / (f(R_m) − f(R)) ) dR/R = 1,      ΔT = ∫ from R₊ to R_m of dR / sqrt( f(R_m) − f(R) ).

**Earlier work.** The k = 0 conjecture was proved by Li, Khodabakhshi and Lü (arXiv:2512.24421, Phys. Lett. B 2026), assuming the weak energy condition. That paper does not treat k = 1. We found no treatment of the k = 1 conjecture.

## Results

**Theorem 1 (the k = 1 conjecture is false, and no constant works).** For every M > 0 and every C there is a smooth, asymptotically flat, static black hole of mass M, with a non-degenerate horizon, satisfying the weak, dominant and strong energy conditions at every r > 0, and a closed star released from rest at its critical radius, itself satisfying the same energy conditions, with ΔT > C·M.

**Theorem 2 (a corrected statement).** Let m be nondecreasing with m(R_m) ≤ M, and compare with Schwarzschild of mass M for the *same* turning radius R_m > 2M. Then the critical starting radius and ΔT are at most the Schwarzschild ones.

So the conjecture fails only because black holes other than Schwarzschild allow smaller turning radii.

## Proof of Theorem 1

Let t ≈ 0.7654 solve 2t·arctan t = 1. For f(r) = d(1 − a/r) and R_m = a(1 + t²), both integrals are elementary:

* the critical integral is 2t·arctan t = 1, and it does not depend on d, because d cancels in f(R_m)/(f(R_m) − f(R));
* ΔT = (a/√d)·K, where K = √(1+t²)·(t + (1+t²)·arctan t) ≈ 2.268.

Schwarzschild is d = 1, a = 2M, which gives the paper's 4.536 M. Making d small makes ΔT large. It remains to extend f from [a, R_m] to an asymptotically flat black hole whose mass stays comparable to a.

Take m(r) = a·( d/2 + (1−d)/2·H(r/a) ) with H(0) = 0 and H′ = g, where g = exp(−∫q) and q(y) = 2θ(y−2)·y/(1+y²), with θ a smooth step from 0 (at 0) to 1 (at 1). Then

* g = 1 on [0, 2], so f(r) = d(1 − a/r) for r ≤ 2a, and R_m < 2a because t < 1;
* g(x) is a constant times 1/(1+x²) for x ≥ 3, so H has a finite limit S (≈ 5.24) and the mass is M = a·( d/2 + (1−d)S/2 ) ≤ a·S;
* f > 0 for r > a, because H(x) ≤ x.

With ρ = −p_r = m′/(4πr²) and p_θ = −m″/(8πr), all energy conditions follow from m′ ≥ 0, m″ ≤ 0 and −r·m″ ≤ 2m′. These hold since m′ = (1−d)g/2, g′ = −q·g, and 0 ≤ y·q(y) ≤ 2.

The example has a singular centre, with m(0) = a·d/2 > 0, just as Schwarzschild has m(0) = M. The paper only asks for m(r) to increase to m(∞) = M, so the example is within its class.

Inside the star the density is 3m/(4πR³) and the pressure is −m′/(4πR²). All energy conditions follow from 0 ≤ R·m′(R) ≤ m(R), and here m − R·m′ = a·d/2 > 0.

Finally ΔT/M ≥ K/(S·√d), which is unbounded as d → 0. ∎

Numbers for M = 1 (`check.py`): d = 0.01 gives horizon 0.3846, R_m = 0.6099 and ΔT = 8.72, compared with 4.54 for Schwarzschild. d = 0.0001 gives ΔT = 86.5.

## Proof of Theorem 2

Let h(R) = sqrt( f(R_m)/(f(R_m) − f(R)) )/R, and h_S the same for Schwarzschild. Since m(R) ≤ m(R_m) = μ ≤ M, we have f(R_m) − f(R) ≤ 2μ(1/R − 1/R_m), and (1 − 2μ/R_m)/μ decreases in μ. Hence h ≥ h_S on [2M, R_m). Both densities have total mass 1 on their intervals, and h starts earlier (R₊ ≤ 2M). So the critical radius R₀ is at most the Schwarzschild one S₀, and comparing ∫(R − R₀)h with ∫(R − R₀)h_S shows that the mean of R is smaller for h. Finally ΔT is this mean divided by sqrt(f(R_m)), and f(R_m) ≥ f_S(R_m). ∎ This is the same kind of comparison that Li, Khodabakhshi and Lü use for k = 0.

## Lean check

`lean/HorizonFormationTime.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms. Nothing is assumed.

* `formation_time_unbounded`: Theorem 1, including smoothness, the limit of m, the horizon, and the energy conditions of exterior and star.
* `schwarzschild`: Schwarzschild satisfies the same definitions, with its critical radius and ΔT in closed form.
* `conjecture_90_false`: the negation of conjecture (90).
* `same_radius_bound`: Theorem 2.

The definitions `crit` and `dT` are the paper's (87)/(91) and (88)/(92); `rho` and `pt` are computed from f as in (2) and (3), with pt written with its factor 1/(8π); `rhoStar` and `pStar` are (10) and (11). The derivation of these formulas from Einstein's equations is the paper's and is not in Lean. The number 2.268 is only computed numerically.
