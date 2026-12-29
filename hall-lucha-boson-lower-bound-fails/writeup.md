# The Hall–Lucha lower bound for semirelativistic N-boson systems fails for every N ≥ 3

**AI-assisted proof (Claude)**

## In short

Hall and Lucha (arXiv 0704.3580, J. Phys. A 40 (2007) 6183) proposed a lower bound for the ground-state energy of N identical bosons with Salpeter kinetic energy and an attractive pair potential. It reduces the problem to a scaled one-body problem: E ≥ E\_c^L. They proved it for N = 3 (every mass) and for N = 4 with m = 0. A companion preprint (arXiv 0706.0710) claims a proof for m = 0 and every N.

We show:

* **(A)** The inequality ⟨H⟩ ≥ ⟨H\_c⟩ that the papers state for every translation-invariant boson state fails for every N ≥ 3 and every m ≥ 0, whatever the potential. The proofs in the papers for N = 3, for N = 4 with m = 0, and for m = 0 with all N therefore do not hold. In particular, arXiv 0706.0710 states its Theorem 1, ⟨δ(0,N)⟩ = 0, for the lowest boson eigenstate, but its proof uses only boson symmetry and so would give the same for every boson state; Part A shows that this cannot be.
* **(B)** The energy bound E ≥ E\_c^L itself fails for every N ≥ 3 and every m ≥ 0. We give an explicit potential V that is smooth, strictly increasing and confining.

**Caveat.** Our potential grows like exp(r²/4). It is attractive and increasing, but it is not a physical potential. We have not settled whether E ≥ E\_c^L holds for the potentials tabulated in the papers (linear, Coulomb plus linear). For those, the bound is now unproved rather than disproved. For the harmonic oscillator, the large-mass limit and static gravity, the bound is known by other arguments the authors cite, and nothing here affects those cases.

Lean: Part A is complete in Lean (lean/PartA.lean, standard axioms). Part B is also in Lean (lean/PartB.lean, standard axioms), with the kinetic energy defined by subordination with the explicit heat kernel; that this equals the Fourier definition is a standard identity, taken by hand. See "Lean status".

## Setting

H = Σ\_{i=1}^N √(|p\_i|² + m²) + Σ\_{i<j} V(r\_ij) on L²(ℝ^3N), bosons, centre of mass removed: states are functions of Jacobi relative coordinates ρ\_2, …, ρ\_N with conjugate momenta π\_k. Write γ = N(N−1)/2, λ = 2(N−1)/N, a = (N−1)/N, c = (N−1)/(2N).

The papers use three objects:
* the model H\_c = Σ\_{i<j} [γ^{-1} √(γ|p\_i − p\_j|² + (mN)²) + V(r\_ij)] (eq. 2.5);
* the reduced one-body operator 𝓗 = N√(λp² + m²) + γV(r) on L²(ℝ³) (eq. 2.8–2.9), with ⟨H\_c⟩ = ⟨𝓗⟩ for boson states;
* E\_c^L = inf spec 𝓗 (eq. 2.11).

The conjecture (2.10) is ⟨H⟩ ≥ ⟨H\_c⟩, which is ⟨δ(m,N)⟩ ≥ 0 with (eq. 2.13)

δ(m,N) = Σ\_i √(|p\_i|² + m²) − (2/(N−1)) Σ\_{i<j} √(c|p\_i − p\_j|² + m²).

Its consequence (2.11) is E ≥ E\_c^L. The papers write "Theorem" for N = 3 (0704.3580 Thm 3), N = 4 with m = 0 (Thm 2) and m = 0 with every N (0706.0710 Thm 1: "⟨δ(0,N)⟩ = 0"). 0706.0710 states Theorem 1 for the lowest eigenstate, but its proof uses only the boson symmetry of the state, so it would give the same bound for every bosonic state. Part A shows that this stronger statement is false, so the proof cannot be right as written. Their proofs treat mean lengths ⟨|p\_i|⟩ and ⟨|p\_i − p\_j|⟩ as the side lengths of an actual triangle or tetrahedron.

Jacobi facts used below. Let b\_i ∈ ℝ^{N−1} be column i of the Jacobi matrix with its centre-of-mass row removed. Then p\_i = b\_i·π, r\_i − r\_j = (b\_i − b\_j)·ρ, |b\_i|² = a, b\_i·b\_j = −1/N for i ≠ j, and |b\_i − b\_j|² = 2. We write hats for unit vectors and b̂\_ij = (b\_i − b\_j)/√2, so r\_ij = √2 |b̂\_ij·ρ| and |p\_i − p\_j| = √2 |b̂\_ij·π|.

## Part A: the state inequality fails

δ is symmetric under permutations of the particles. At p = (e, −e, 0, …, 0) with |e| = 1 and m = 0,

δ = 2 − (2/(N−1)) · √c · (2 + 2(N−2)) = 2 − 4√c < 0,

because c ≥ 1/3 > 1/4 for N ≥ 3. For m > 0 use √(x² + m²) ≤ x + m and √(y + m²) ≥ √y. At p = L(e, −e, 0, …, 0) this gives δ ≤ (2 − 4√c)L + (N)m, which is negative for L > Nm/(4√c − 2).

Take any boson state whose momentum density (on the hyperplane Σp\_i = 0, in Jacobi momenta) is supported where δ < 0. For example, normalise the indicator of {δ < 0, Σ|p\_i| < R}, which is open, bounded, nonempty and permutation invariant. Its kinetic energy is finite and ⟨δ⟩ = ∫ δ |Ψ̂|² < 0. Since ⟨H⟩ − ⟨H\_c⟩ = ⟨δ⟩ for every potential (the potential terms are identical), (2.10) fails. The claim ⟨δ(0,N)⟩ = 0 for every state fails too. The isotropic Jacobi Gaussian gives ⟨δ⟩ = 0, because every p\_i and every √c(p\_i − p\_j) then has the same Gaussian law, while the state above gives < 0.

Example: N = 4, m = 1, p = (3, −1, −1, −1)/2 gives δ ≈ −0.0054.

## Part B: the energy bound fails

**The functions.** Let

K(x) = (2√π)^{-1} ∫\_0^∞ (1 − e^{−sm²} (1+2sa)^{−3/2} exp(x² sa/(1+2sa))) s^{−3/2} ds,  x ≥ 0.

By the subordination identity √(aP² + m²) = (2√π)^{-1} ∫\_0^∞ (1 − e^{−s(aP²+m²)}) s^{−3/2} ds and the explicit heat flow e^{−saP²} e^{−|X|²/2} = (1+2sa)^{−3/2} exp(−|X|²/(2(1+2sa))) in ℝ³,

K(|X|) = [√(aP² + m²) g](X) / g(X),  g(X) = e^{−|X|²/2}.

The integral converges: the integrand is O(s^{−1/2}(1 + x²)) near 0 and O(s^{−3/2}(1 + e^{x²/2})) at ∞. K is smooth and strictly decreasing, since the integrand increases in x. For m = 0, K(x) ≈ −C e^{x²/2} x^{−4}.

**The potential.** V(r) := −(2/(N−1)) K(r/√2). It is smooth, strictly increasing (attractive), bounded below by V(0), and confining, growing like e^{r²/4}.

**Step 1: H\_c and 𝓗 have eigenvalue 0.** Let Ψ(ρ) = exp(−|ρ|²/2) on ℝ^{3(N−1)}. It is isotropic, so boson symmetric. A function of b̂·π acts on Ψ only through the coordinate b̂·ρ. One pair term of H\_c is (2/(N−1))√(c|p\_i − p\_j|² + m²) + V(r\_ij) = (2/(N−1))√(a|b̂\_ij·π|² + m²) + V(√2|b̂\_ij·ρ|), using c·2 = a. Acting on Ψ it gives [(2/(N−1))K(|b̂\_ij·ρ|) + V(√2|b̂\_ij·ρ|)]Ψ = 0. Hence H\_cΨ = 0. For the one-body operator, take φ(r) = exp(−r²/4), the r-marginal of Ψ (r = √2 ξ with ξ = b̂\_12·ρ). The same computation gives 𝓗φ = 0.

**Step 2: E\_c^L = 0.** E\_c^L ≤ ⟨φ, 𝓗φ⟩ = 0. For the reverse inequality, write the kinetic form by subordination:

⟨ψ, √(λp² + m²) ψ⟩ = (2√π)^{-1} ∫\_0^∞ s^{−3/2} (‖ψ‖² − e^{−sm²} ⟨ψ, P\_s ψ⟩) ds,

where P\_s = e^{−sλp²} is convolution with the positive, symmetric Gaussian kernel k\_s. This equals the Fourier definition by Plancherel and the scalar identity above, for every ψ with finite kinetic form. For each s and every real ψ (the forms are real, so the complex case splits into real and imaginary parts), 2|ψ(x)ψ(y)| ≤ ψ(x)² φ(y)/φ(x) + ψ(y)² φ(x)/φ(y). Integrating against k\_s(x − y) and using the symmetry of k\_s gives

⟨ψ, P\_s ψ⟩ ≤ ∫ (P\_s φ/φ)(x) ψ(x)² dx.

Insert this into the subordination formula. The resulting integrand is s^{−3/2}(1 − e^{−sm²} P\_sφ/φ)ψ², whose s-integral is the function F with 𝓗φ = (NF + γV)φ = 0. The exchange of the s- and x-integrals is justified separately on the positive and negative parts: the negative part is dominated by s^{−3/2} e^{−sm²}(P\_sφ/φ) ψ², whose double integral is comparable to ∫|V|ψ², finite in the form domain. This gives ⟨ψ, 𝓗ψ⟩ ≥ ∫ (NF + γV) ψ² = 0 for every ψ in the form domain of 𝓗. So E\_c^L = 0. No form-core argument is needed, because the bound holds for every ψ with finite energy.

**Step 3: ⟨Ψ, HΨ⟩ = 0 and HΨ = WΨ.** The kinetic term √(|p\_i|² + m²) = √(a|b̂\_i·π|² + m²) acts along b̂\_i, giving K(|b̂\_i·ρ|)Ψ. With Step 1,

HΨ = H\_cΨ + δΨ = WΨ,  W(ρ) = Σ\_i K(|b̂\_i·ρ|) − (2/(N−1)) Σ\_{i<j} K(|b̂\_ij·ρ|),

and ⟨Ψ, WΨ⟩ = ⟨Ψ, δΨ⟩ = 0 by Part A's Gaussian remark. Ψ is in the form domain: ∫ V(r\_ij) Ψ² < ∞ because V(√2 ξ) e^{−ξ²} ≈ e^{−ξ²/2}.

**Step 4: W is not zero.** Along ρ = t b̂\_1 ⊗ e (|e| = 1), we have |b̂\_1·ρ| = t, |b̂\_i·ρ| = t/(N−1) for i ≠ 1, |b̂\_1j·ρ| = t√(N/(2(N−1))), and b̂\_ij·ρ = 0 for i, j ≠ 1. For N ≥ 3 the first is strictly the largest, so W(t b̂\_1 ⊗ e) ≈ K(t) → −∞. W is continuous, so W < 0 on an open set U, which we may take permutation invariant (W is symmetric). For N = 2 the same formula gives W ≡ 0, as it must.

**Step 5: E < E\_c^L.** Let χ ≥ 0 be a nonzero, permutation-symmetric, Lipschitz function with compact support in U, for instance a sum of tent functions on the orbit of a small ball. Its form is finite: ⟨χ, (1 − P\_s)χ⟩ = ½ ∬ k\_s(y) |χ(x) − χ(x − y)|² ≤ C s for s ≤ 1, and the s > 1 part is bounded by ‖χ‖² ∫\_1^∞ s^{−3/2}; the potential term is finite because V is bounded on supp χ. The cross term is

q(Ψ, χ) = ∫ χ W Ψ < 0.

For the kinetic part this exchanges the s-integral with ∫χ(…), which is dominated on the compact support. So q(Ψ + tχ) = 2t q(Ψ, χ) + t² q(χ) < 0 for small t > 0, and E ≤ q(Ψ + tχ)/‖Ψ + tχ‖² < 0 = E\_c^L.

## Numerical checks (scripts in this folder)

* k.py: W along b̂\_1, N = 2..5, m = 0 and 1. N = 2 gives 0 to 10⁻⁴. For N ≥ 3 it is strictly negative, e.g. N = 3, m = 0: W(3) = −0.48, W(5) = −628.
* mc.py: Monte Carlo ⟨W⟩\_Ψ is 0 within error (N = 3, m = 0; N = 4, m = 1).
* var.py, var2.py: Rayleigh–Ritz on span{Ψ, symmetrised anisotropic Gaussians}. Matrix elements are reduced to one-dimensional integrals; ⟨Ψ, HΨ⟩ comes out as 4·10⁻¹² ≈ 0. Lowest values, all below E\_c^L = 0:

| N | m | lowest value |
|---|---|---|
| 3 | 0 | −2.0·10⁻⁵ |
| 3 | 1 | −1.9·10⁻⁶ |
| 4 | 0 | −2.4·10⁻⁴ |
| 4 | 1 | −5.1·10⁻⁵ |
| 5 | 1 | −1.8·10⁻⁴ |

## Lean status

* lean/PartA.lean (346 lines, standard axioms): `HallLucha.state_counterexample`. For every N = n + 3 ≥ 3 and m ≥ 0 there is a measurable ψ on the hyperplane Σp\_i = 0 (in the coordinates p\_1, …, p\_{N−1}). It is invariant under every particle permutation and normalised (∫ψ² = 1), has finite kinetic energy, and satisfies ∫ δ ψ² < 0, with δ exactly as in eq. (2.13). Lebesgue measure in these coordinates is a constant multiple of Lebesgue measure in Jacobi momenta.
* lean/PartB.lean (2,618 lines, standard axioms, no sorry): Part B. Main theorem `HallLucha.hall_lucha_energy_bound_fails`: for every N = n + 3 ≥ 3 and every m there is a continuous potential V, nondecreasing on [0, ∞) (namely V(r) = −(2/(N−1)) K(r/√2)), such that
  \* some bosonic N-body state ψ (continuous, invariant under every particle permutation, ∫ψ² > 0, finite kinetic form for every particle, finite ∫ Σ\_{i<j} |V(|r\_i − r\_j|)| ψ²) has ⟨ψ, Hψ⟩ < 0 (`CMs.nbody_state`), so E < 0;
  \* every one-body state φ with ∫φ² < ∞, finite kinetic form and ∫ |V(|r|)| φ² < ∞ has ⟨φ, 𝓗φ⟩ ≥ 0 for the reduced Hamiltonian 𝓗 = N√(λp² + m²) + γV(r), λ = 2(N−1)/N, γ = N(N−1)/2 (`Q1_nonneg`, from `kinetic_ge_K_full`), so E\_c^L ≥ 0.

  Setting in Lean: configurations in the centre-of-mass frame form the subspace Σ\_i r\_i = 0 of (ℝ³)^N, with Lebesgue measure from its inner product. Particle i is moved by the shift (δ\_ik − 1/N)z. The kinetic energy √(p² + m²) is defined by subordination: ⟨ψ, √(p² + m²)ψ⟩ = (2√π)⁻¹ ∫\_0^∞ s^{−3/2}(∫ψ² − e^{−sm²}⟨ψ, e^{−sp²}ψ⟩) ds, and e^{−sp²} is the explicit heat kernel along that shift. Main steps: ⟨Ψ, HΨ⟩ = 0 for the Gaussian, by a reflection symmetry of the centre-of-mass space (`CMs.QN_Ψ`); the energy of Ψ + tχ is 2t∫WΨχ + t²⟨χ, Hχ⟩ (`CMs.Bump.QN_expand`); finite kinetic energy of any bounded, Lipschitz, compactly supported χ, from 0 ≤ ∫χ² − ⟨χ, e^{−sp²}χ⟩ ≤ Ms; ∫WΨχ < 0 for the bump symmetrised over all permutations, placed where W < 0 (`CMs.cross_neg`). The one-body bound uses an argument that covers the full form class: the positive part of the subordination integrand is bounded independently of r, and the negative part is controlled by ∫|K|φ², so Fubini applies with no extra assumption on φ.
* By hand, not in Lean: (i) that the subordination form with the explicit heat kernel equals ⟨ψ, √(p² + m²)ψ⟩ defined through the Fourier transform. This is a standard identity (Plancherel, the Fourier transform of a Gaussian, and Tonelli in s; see Lieb–Loss, Analysis, Section 7.12). It is used twice: for the one-body form Q1, and for each particle's kinetic term √(p\_i² + m²) on the centre-of-mass space, where the heat flow moves particle i by D\_i z = (δ\_ik − 1/N)z. (ii) Reading E and E\_c^L as infima of these forms over states with finite forms, as in the papers' variational definition. No reduction from H\_c is needed: eq. (2.11) defines E\_c^L directly as the infimum of the one-body problem, and that one-body form is exactly Q1 in Lean.

## Earlier work and users of the bound

* The bound and its partial proofs: Hall–Lucha arXiv 0704.3580 (J. Phys. A 40 (2007) 6183) and arXiv 0706.0710 (preprint). Their follow-up arXiv 0908.2815 (J. Phys. A 42 (2009) 395303) uses a different reduction and does not rely on the conjecture.
* Papers that use the 2007 bound as a lower bound: C. Semay, arXiv 1307.5158 (Results in Physics 3 (2013)), and Buisseret–Matagne–Semay on light baryons (Phys. Rev. D 82 (2010) 056008).
* We found no earlier statement that the bound or its proofs fail. We searched GitHub issues, READMEs and code (by both arXiv ids, the authors and the topic), indexes of AI-written preprints and results, DataCite, and OpenAlex (title search and all 13 citers of the journal version, by title, with the sources of 1307.5158 and 0908.2815 read for the relevant passages).
