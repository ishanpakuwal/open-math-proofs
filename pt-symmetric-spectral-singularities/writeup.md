# Two conjectures on PT-symmetric potentials: a real bound state can coexist with a spectral singularity, and there can be two singularities

**AI-assisted proof (Claude)**

## The question

A complex potential V(x) is PT-symmetric when V(−x)\* = V(x): gain on one side is balanced by loss on the other. For −ψ″ + Vψ = Eψ with V → 0 at infinity, two special things can happen.

* A **discrete eigenvalue**: a nonzero solution with ψ(±∞) = 0. It may be real, or come in complex conjugate pairs.
* A **spectral singularity** at E = k² > 0: a nonzero solution with only outgoing waves on both sides, so that reflection and transmission are infinite (the threshold of a laser). In a PT-symmetric potential the time-reversed solution exists at the same energy (perfect absorption), and the singularity is called self-dual.

For V(x) = V₁ f_even(x) + i V₂ f_odd(x), with f_even positive and both parts vanishing at infinity, Z. Ahmed and co-authors conjectured:

1. *Mutual exclusion.* "a CPTSSP having real discrete eigenvalues cannot have an SDSS and vice-versa. Hence these two are mutually exclusive" (Ahmed, Kumar, Ghosh, Phys. Rev. A 98, 042101, 2018, arXiv:1806.06578, Conclusions; CPTSSP is a complex PT-symmetric scattering potential, SDSS a self-dual spectral singularity). An earlier form is in Ahmed, J. Phys. A 47, 385303 (2014), arXiv:1404.1679: with unbroken symmetry (real discrete spectrum) there is neither a spectral singularity nor perfect absorption; "This, however, requires a proof." It is repeated in arXiv:1410.5530, and arXiv:1411.3231 says the same of complex potentials in general: "it requires a proof either ways."
2. *Uniqueness.* "A parametrically fixed CPTSSP can have at most one spectral singularity: none or one. No exception to this exists so far." (2018, abstract and Conclusions)

## The answer

**Both are false.** For conjecture 1 there is a smooth counterexample inside the authors' class (Theorem A) and one with point interactions whose whole discrete spectrum is known (Theorem 1). For conjecture 2 the counterexample uses point interactions only (Theorem 2).

**Theorem A (smooth).** Write S = 1/cosh x, T = tanh x, q = 100S⁴ − 100S² + 169, and

V = −f_even + i f_odd,

f_even = S²(15210000S⁸ − 34800000S⁶ + 11159800S⁴ + 41588000S² + 5942209)/(676q²),

f_odd = S T(30000S⁸ − 50000S⁶ + 306400S⁴ − 300700S² + 129389)/(2q²).

Both functions are smooth and vanish exponentially at infinity, f_even is even and positive, and f_odd is odd. This V has the real discrete eigenvalue E = −144/169 and, at E = 25/169, a self-dual spectral singularity.

The other two theorems use three point interactions, a model of the kind the 2018 paper itself also uses:

V(x) = iβ δ(x+a) + c δ(x) − iβ δ(x−a), so f_even = δ(x), f_odd = δ(x+a) − δ(x−a).

**Theorem 1.** Let β = 1, c = −1 and a = 4π/(3√3). The discrete spectrum consists of exactly one energy, which is real and negative (about −0.194). There is no complex eigenvalue, so PT symmetry is unbroken. At the same time E = 3/4 is a self-dual spectral singularity.

**Theorem 2.** For a = 1 there are real β > 0 and c such that the same potential has two self-dual spectral singularities, at two different energies. Numerically β ≈ 5.0362, c ≈ 2.7473, k₁ ≈ 2.5993, k₂ ≈ 4.0890.

These are statements about the model equation the conjectures are about. They are mathematical, not measurements of a material.

## Why it happens

The bound state lives in the attractive well in the middle. The singularity is a resonance between the gain and the loss at the two outer points. The two mechanisms are largely separate, so nothing stops them from occurring together. In the paper's own delta model, V = (V₁ − iV₂)δ(x+a) + (V₁ + iV₂)δ(x−a), the attraction sits at the same two points as the gain and loss, so the two effects are tied together. Moving the attraction to the middle separates them.

## Proof

*Theorem A.* We look for a potential from its solutions instead of the other way round. Let ω = S + iT, a point moving along the unit circle as x runs over the line, and t = ω²/5. Put

u = −T(1 − t²)/(1 + t²) − iS/2, w = u − iω(1 − it)/(1 + it).

A direct calculation gives u′ + u² = V + 144/169 and w′ + w² = V − 25/169. So φ = exp ∫u and ψ = exp ∫w solve the equation at the two energies. As x → ±∞, u tends to ∓12/13 and w tends to ±5i/13, both exponentially fast. So φ decays like e^{−12|x|/13}, a bound state, and ψ behaves like a nonzero multiple of e^{5i|x|/13}, a purely outgoing wave. The time-reversed solution, the complex conjugate of ψ(−x), gives the perfect absorption. The numbers 5, 12, 13 come from one member of a family with E₀ = −κ², E = k², κ² + k² = 1.

*Point interactions.* Write E = −s² with Re s ≥ 0. A solution that decays (Re s > 0) or is outgoing (s = −ik) on both sides is a sum of waves e^{−s|x−p|} emitted by the three points p. Self-consistency at the three points is a 3 × 3 linear system. With z = 2s and X = e^{−az} its determinant is

D = (z² + β²)(z + c) − 2cβ² X + β²(c − z) X².

*Theorem 1.* For β = 1, c = −1 this factorises: D = −(X + z − 1)((1 + z)X − (1 + z²)).

* First factor, e^{−az} = 1 − z. By convexity there is exactly one real root z > 0, because a > 1. For a root z = x + iy with x > 0, y ≠ 0, put X₀ = ax and φ = ay. The two real equations give φ(e^{X₀} − cos φ) = X₀ sin φ. This is impossible, since e^{X₀} − cos φ > X₀ and |sin φ| ≤ |φ|.
* Second factor, (1 + z)e^{−az} = 1 + z². The value a is chosen so that z = ±i√3 are roots, and these are the singularity k = √3/2. There is no root with Re z > 0. If |y| ≥ √3 or y = 0, the right side has the larger modulus. If 0 < y < √3, the equation forces sin(ay) < y cos(ay), but elementary estimates give sin(ay) ≥ y cos(ay) for 0 < y ≤ √3, with equality exactly at y = √3.
* Energies E ≥ 0 are not eigenvalues either: a solution that tends to 0 at +∞ vanishes beyond the last point, and then everywhere, by continuity and the jump conditions.

*Theorem 2.* For real k > 0, D = 0 holds whenever β² sin² ka = k² and c sin ka cos ka = −k cos 2ka. Take a = 1, k₁ = π − u and k₂ = π + v with 0 < u, v < π/3. Both pairs of equations hold with the same β and c as soon as 2 cos u cos v = 1 and (π − u)/sin u = (π + v)/sin v. Define v by the first equation. The second then has a solution by the intermediate value theorem, because (π + v) sin u − (π − u) sin v changes sign between u = 0 and u = π/3.

## Lean

Lean 4.36.0, Mathlib v4.36.0. Both files are complete, with the standard axioms only and no assumption left open.

`SmoothPT.lean` proves Theorem A as `smooth_counterexample`. It includes smoothness, parity, positivity and decay of f_even and f_odd, the eigenvalue, the spectral singularity and the perfect absorption. Here "outgoing" means that ψ e^{∓ikx} has a nonzero limit as x → ±∞.

`PTSymmetric.lean` proves Theorems 1 and 2:

* `Solves`: the Schrödinger equation with point interactions (ψ continuous, the equation between the points, ψ′ jumps by strength times ψ),
* `IsEigenvalue`, `IsSpectralSingularity`, `IsPerfectAbsorption`, `IsSelfDual`: the definitions above,
* `pt_symmetric`: the potential is PT-symmetric,
* `eigenvalue_iff`: E is an eigenvalue exactly when E = −s² with Re s > 0 and D = 0,
* `bound_state_with_spectral_singularity`: Theorem 1,
* `two_spectral_singularities`: Theorem 2.

The numerical values quoted above are not part of the Lean proof.

## What is not proved

* Conjecture 2 is refuted only with point interactions. We have no smooth example with two singularities.
* For the smooth potential of Theorem A we prove that the real eigenvalue is there, not that it is the only one. Numerically it is the only eigenvalue in the region searched (`check_smooth.py`, `check-smooth-output.txt`), which would mean that PT symmetry is unbroken. That the discrete spectrum can be entirely real is proved for the point interactions (Theorem 1).
* `check.py` (output in `check-output.txt`) also replaces each delta by a Gaussian of width 0.1 or 0.3. The bound state and the singularity still occur together there. This is numerical only.
* The 2018 paper's other observations, for example that the singularity usually lies above the real parts of the complex pairs, are not addressed.

## Earlier work

* Konotop, Lakshtanov, Vainberg, arXiv:1812.05499 (2019), mention conjecture 2 and build potentials with two singularities, without saying that a PT-symmetric one is among them. Konotop and Zezyulin, arXiv:2005.01383 (2020), give potentials with two and three singularities. Their PT-symmetric example has one self-dual pair at ±k; their potential with a self-dual pair and a third singularity is not PT-symmetric.
* Konotop and Zezyulin, arXiv:1708.08375 (2017), show that a PT-symmetric potential with purely continuous real spectrum can pass through a self-dual singularity. That already shows singularities are not confined to broken symmetry when there are no bound states. The case with a real bound state is the one the conjecture is about.
* Tricoli and Krapez, arXiv:2009.10464 (2020), build a smooth PT-symmetric potential with one real bound state by a Darboux transformation. The spectral singularity they report appears only at a stronger gain and loss, after the symmetry is broken.
* We searched arXiv, the web, GitHub and Zenodo records on 27 December 2026 and found no earlier answer to either conjecture. Lists of citing papers could not be searched completely.
