# N bodies chasing each other on Bernoulli's lemniscate: the choreography conjectures of Lopez Vieyra and Turbiner

**AI-assisted proof (Claude)**

## The question

Put N equal masses on the figure-eight curve of Bernoulli, (x² + y²)² = x² − y², all running along it with the same motion and equal time delays. Such a motion is called a *choreography*. Fujiwara, Fukuda and Ozaki (2003) found that three bodies can do this under a pair force, and Lopez Vieyra (2019) found two such motions for five bodies.

J. C. Lopez Vieyra and A. V. Turbiner, *Superintegrability of (2n+1)-body choreographies, n = 1, 2, 3, …, ∞, on the algebraic lemniscate by Bernoulli (inverse problem of classical mechanics)*, arXiv [2103.14642](https://arxiv.org/abs/2103.14642), Int. J. Mod. Phys. A 36, 2150116 (2021), studied N = 2n+1 bodies with positions

x(t) = sn t / (1 + cn² t), y(t) = sn t cn t / (1 + cn² t), body j at time t + jτ/N, τ = 4K(k),

where the modulus k is one of the solutions k₁, …, k_n of

dn((1 + 2m/N) K(k), k) = 1/√2, m = 1, …, n. (*)

They checked numerically up to N = 21, and conjectured for every n, that:

1. the motion solves Newton's equations for the pair potential V = ¼ log I₁ − β I_HR, where I₁ is the product of the squared distances r²(i, i+m) and I_HR is the sum of all squared distances;
2. the following are constant: I₁, the sum I₂ of the same distances r²(i, i+m), I_HR, the kinetic energy T, the product of the squared velocities T̃ = v₁² ⋯ v_N², and the mixed quantities J_i = v_i² + (k² − ½)/N² · Σ b r² (= ½, for suitable numbers b).

## The result

**All of this is true, for every odd N ≥ 3 and every m.** In addition:

- For each m with 0 < m < N/2, equation (*) has exactly one solution k_m in (0, 1). It lies in (1/√2, 1), and k₁ < k₂ < ….
- The strength of the repulsion is exactly **β = (k² − ½)/(2N)**.
- In J_i one can take whole numbers: b = N − 1 for pairs containing body i, and b = −1 for all other pairs.
- Interacting bodies never collide.
- **Even N** works too for Newton's equations, the centre of mass, the angular momentum, I₁, I_HR, T and J_i, whenever 0 < m < N/2. I₂ is constant if N ≠ 4m. The product T̃ is *not* constant for N = 4, 6, 8 in the cases computed, so oddness matters there. (For even N, opposite bodies pass through the centre together, but only the harmonic force, which is not singular, acts between them.)

This is an exact statement about solutions of Newton's equations for one specific pair potential. The potential (logarithmic attraction between selected pairs, harmonic repulsion between all pairs) is a mathematical model, not gravity in space, and nothing is claimed about stability.

## Why it is true

Put a = 2mK/N, so that bodies i and i+m are a time 2a apart. Write A, B, E for sn a, cn a, dn a. Since dn(K + a) dn a = k′, condition (*) says dn² a = 2(1 − k²), that is

k²A² = 2k² − 1, k²B² = 1 − k².

**Step 1: every position is a chord.** Let P(t) = (cn t/dn t, −B/dn t). Because k²cn² + (1 − k²) = dn², the point P(t) stays on a fixed circle of radius 1/k around the origin. The addition formulas give

z(t) = (P(t − a) − P(t + a)) / (2A).

So the N position vectors are, up to scale, the sides of a closed polygon inscribed in a circle. They add up to zero, which is the centre of mass statement. This works only for the special k.

**Step 2: Newton's equations.** Let Δ(t) = z(t + a) − z(t − a) be the separation of two interacting bodies. Step 1 and the addition formulas give

|Δ|² = 4(2k² − 1) dn² t / (1 − k²(3 − 4k²)² sn² t),

and Δ/|Δ|² turns out to be a cubic polynomial in the components of P. By the differential equations of cn/dn and 1/dn, that polynomial is exactly P″ − (k² − ½)P divided by −A. So by Step 1

z″ − (k² − ½) z = ½ [Δ/|Δ|² (t + a) − Δ/|Δ|² (t − a)].

The right side is the force from the two neighbours at times t ± 2a under ¼ log r². The term (k² − ½) z is the force of the repulsion −β Σ r² with β = (k² − ½)/(2N), because the centre of mass is at the origin.

**Step 3: constants of the motion.** For any shift b put F_b(t) = dn² t / (dn² b − k² cn² b sn² t) and μ = 1/dn². Then

- F_b′ is a constant multiple of μ(t + b) − μ(t − b) (when cn b ≠ 0);
- (log F_b)″ = −(1 − k²) [μ(t + b) + μ(t − b) − 2μ(t)].

Summed over all bodies, each right side cancels if the shift b permutes the time delays (for μ, which has period 2K, modulo 2K). Now v² = (1 − k²) F_a, and |Δ|² is a constant multiple of F_{2a}. So the sums of v² and of |Δ|² are constant. The sums of log v² and log |Δ|² have zero second derivative and are periodic, so they are constant too, which gives T̃ and I₁. For T̃ the shift is a = m/2 delays. This is a whole number of delays modulo 2K = N/2 delays when N is odd, which is where oddness is used. Angular momentum telescopes in the same way.

Along the curve v² + (k² − ½)|z|² = ½. Hence I_HR = N Σ|z|² is constant. With the centre of mass at zero, |z_i|² is a combination of the squared distances, and this gives J_i = ½.

**Step 4: the moduli.** With r = 2m/N, equation (*) is equivalent to a = rK, where sn a = √(2k² − 1)/k. The ratio a/K is 0 at k = 1/√2 and tends to 1 as k → 1, because K − a stays below π while K grows without bound. So a solution exists. For uniqueness and order, K − a = ∫₀^{π/4} (k² − sin² t)^(−1/2) dt decreases with k while K increases.

## A small correction

For m = 1 and large N the paper fits β ≈ 0.2509 (k² − ½)^1.489 and suggests β ≈ ¼ (k² − ½)^{3/2}. The exact formula for β gives the same power 3/2 with a different constant: β ≈ (k² − ½)^{3/2} / (2K(1/√2)) = 0.26968 (k² − ½)^{3/2}, where 1/(2K(1/√2)) = 2√π/Γ(¼)². This remark is by hand (from sn(2K/N) ≈ 2K/N) and checked numerically to N = 1001. It is not in the Lean file.

## What Lean checks

`LemniscateChoreographies.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms. Nothing is assumed. It builds the Jacobi functions from the elliptic integral, proves their derivatives, periods and addition formulas, and then proves:

- `Lemniscate.main`: for odd N and 0 < m < N/2 there is exactly one modulus satisfying (*), and for it the bodies are on the lemniscate, do not collide with the bodies they interact with, satisfy Newton's equations (the accelerations are minus the full gradient of V, stated through all directional derivatives), and have all the constants of the motion above.
- `Lemniscate.isModulus_strictMono`: k₁ < k₂ < ….
- `newton`, `I1_const`, `I2_const`, `kinetic`, `hyperradius`, `mixed`, `com_x`, `com_y`, `angular_momentum`: the same for even N as described above.

Not in Lean: the failure of T̃ for even N (numerical) and the large-N remark.

`check.py` recomputes everything independently with 30 digits for all moduli with N = 3, 5, 7, 9, 11; the largest error is about 1e-24. It reproduces the paper's k² and β for five bodies.

## What stays open

The paper also expects 8n − 1 *independent* constants of the motion for every n (maximal particular superintegrability). Independence, and the further constants beyond those listed, are not addressed here.

## Earlier work

Fujiwara, Fukuda and Ozaki, *Choreographic three bodies on the lemniscate* (2003), treated N = 3, and with coauthors (*N-body choreography on the lemniscate*, 2004) found the condition on k for the centre of mass; according to the 2021 paper, conservation of the angular momentum and of the moment of inertia is also explained there (that article was not available to us). Lopez Vieyra (arXiv 1808.07158) treated N = 5. Searches of arXiv, the web, GitHub and the DataCite index (which covers Zenodo) on 27 December 2026 found no proof of the general statements. The published journal version of the 2021 paper was not read; the arXiv text was.

## Files

- `LemniscateChoreographies.lean`: the Lean proof
- `check.py`, `check_output.txt`: numerical check
