# The Fourier spectral θ-method for advection never preserves positivity on an even grid

**AI-assisted proof (Claude)**

**Source.** Y. Hadjimichael, D. I. Ketcheson, L. Lóczi, *Positivity preservation of implicit discretizations of the advection equation*, arXiv:2105.07403 (May 2021); WIAS Preprint 2846 (2021). Section 4.2, sentence after Proposition 2: "As previously, we conjecture that M₁,ₘ < 0 for all values of ν > 0 and θ ∈ (0, 1]." The authors checked it symbolically for m ∈ {4, 6, 8, 10} and proved it only for ν larger than some ν₀(m, θ) (Proposition 2).

**Result.** The conjecture holds for every even m ≥ 4, every θ ∈ [0, 1] and every ν > 0. So the Fourier spectral collocation discretization of uₜ = a uₓ (periodic), combined with any θ-method, is never positivity preserving when the number of grid points is even.

**What is not covered.** The companion conjecture for arbitrary centered finite-difference stencils (Remark 16 of the paper) fails as worded: some consistent 5-point centered schemes give M₁,ₘ > 0 (see [centered-fd-advection-counterexample](../centered-fd-advection-counterexample/writeup.md)). It stays open for the standard maximal-order centered schemes. Our numerics support it there (orders 2 to 16, even m ≤ 160, see `check.py`), but the argument below uses the linear symbol ψ(x) = x of the spectral method in an essential way.

## Setting

For even m = 2n ≥ 4 let L be the spectral collocation matrix (L_{ij} = (π/m)(−1)^{i+j} cot((i−j)π/m), i ≠ j), and M = (I − θνL)⁻¹(I + (1−θ)νL). The paper derives (proof of Proposition 2, with λ_ℓ = ξ_ℓ = 2π(ℓ−1)/m for 2 ≤ ℓ ≤ m/2):

  M₁,ₘ = −(2ν/m) · S_n(t),  t = θν,

  S_n(t) = Σ_{j=1}^{n−1} x_j (sin x_j + t x_j cos x_j) / (1 + t² x_j²),  x_j = πj/n.

(`check.py` confirms this formula against the matrix M for 1,160 random (m, θ, ν), relative difference below 10⁻¹⁰.)

So the claim is: **S_n(t) > 0 for all n ≥ 2 and t ≥ 0.** For t = 0, S_n(0) = Σ x_j sin x_j > 0 since 0 < x_j < π. Fix t > 0 from now on.

## Step 1: a complex form

Since cos x_{n−j} = −cos x_j, we have Σ_{j=1}^{n−1} cos x_j = 0. Writing t x²cos x/(1+t²x²) = (cos x)/t − (cos x)/(t(1+t²x²)) and dropping the vanishing sum,

  S_n(t) = (1/t) Σ_j (t x_j sin x_j − cos x_j)/(1 + t² x_j²) = −(1/t) Re Σ_j e^{i x_j}/(1 − i t x_j),

because e^{ix}/(1 − itx) = e^{ix}(1 + itx)/(1 + t²x²) has real part (cos x − tx sin x)/(1 + t²x²).

## Step 2: a Laplace transform

Use 1/(1 − itx) = ∫₀^∞ e^{−s} e^{itxs} ds. With D(a) = Σ_{j=1}^{n−1} cos(πja/n),

  Re Σ_j e^{ix_j}/(1 − itx_j) = ∫₀^∞ e^{−s} D(1 + ts) ds = (1/t) ∫₁^∞ e^{−(a−1)/t} D(a) da.

Let E(a) = ∫₁^a D = (n/π)[T(πa/n) − T(π/n)], where T(y) = T_{n−1}(y) = Σ_{k=1}^{n−1} sin(ky)/k. E is bounded and E(1) = 0, so integration by parts gives ∫₁^∞ e^{−(a−1)/t} D(a) da = (1/t) ∫₁^∞ e^{−(a−1)/t} E(a) da. Altogether

  **S_n(t) = −(1/t³) ∫₁^∞ e^{−(a−1)/t} E(a) da.**   (★)

(`check.py` confirms (★) numerically.)

## Step 3: the Gibbs maximum

**Lemma.** For N ≥ 1, T_N(y) = Σ_{k=1}^N sin(ky)/k satisfies T_N(y) ≤ T_N(π/(N+1)) for every real y, with equality only when y ≡ π/(N+1) (mod 2π).

Given the lemma with N = n − 1 (so π/(N+1) = π/n), E(a) ≤ 0 for all a ≥ 1, with equality only at isolated points. Hence the integral in (★) is negative, S_n(t) > 0, and M₁,ₘ < 0. ∎

**Proof of the lemma.** Put K = N + 1. The standard identity Σ_{k=1}^N cos ku = sin(Nu/2) cos(Ku/2)/sin(u/2) gives

  T′(u) = sin(Nu/2) cos(Ku/2) / sin(u/2).

*Critical points in (0, π).* The zeros of cos(Ku/2) there are y_k = (2k−1)π/K, and the zeros of sin(Nu/2) are z_k = 2kπ/N. They interlace strictly: y_k < z_k because (2k−1)N < 2kK, and z_k < y_{k+1} because 2kK < (2k+1)N exactly when 2k < N, that is, when z_k < π. Both factors change sign at each of their zeros, sin(u/2) > 0, and T′ > 0 on (0, y₁). So T′ changes from + to − at every y_k and from − to + at every z_k. The local maxima of T on (0, π) are exactly the y_k < π, and the maximum of T on [0, π] is the largest of T(0) = 0, T(π) = 0 and the T(y_k). Also T(y₁) = ∫₀^{y₁} T′ > 0.

*The local maxima decrease.* Since sin(Nu/2) = sin(Ku/2)cos(u/2) − cos(Ku/2)sin(u/2),

  T′(u) = ½ sin(Ku) cot(u/2) − cos²(Ku/2).

Suppose y_{k+1} < π. On [y_k, y_{k+1}], Ku runs over one period [(2k−1)π, (2k+1)π], so ∫ cos²(Ku/2) du = π/K. For the first term, pair u with u + π/K, using sin(K(u + π/K)) = −sin(Ku):

  ∫_{y_k}^{y_{k+1}} sin(Ku) cot(u/2) du = ∫_{y_k}^{y_k+π/K} sin(Ku) [cot(u/2) − cot((u+π/K)/2)] du < 0,

because sin(Ku) ≤ 0 on [y_k, y_k + π/K] (there Ku ∈ [(2k−1)π, 2kπ]) and cot(·/2) is strictly decreasing and positive on (0, π]. Hence T(y_{k+1}) < T(y_k) − π/K < T(y_k). So on [0, π] the maximum is attained only at y₁ = π/K.

*The rest of the circle.* For y ∈ (π, 2π), T(y) = −T(2π − y) ≤ 0 < T(y₁), by the Fejér–Jackson–Gronwall inequality T_N ≥ 0 on [0, π] (D. Jackson, Rend. Circ. Mat. Palermo 32 (1911); T. H. Gronwall, Math. Ann. 72 (1912)). T is odd and 2π-periodic, which finishes the proof. ∎

## Checks (`check.py`, output in `check_output.txt`)

1. M₁,ₘ < 0 and the formula for M₁,ₘ, for 1,160 random (m, θ, ν) with even m from 4 to 60, θ ∈ [0, 1], ν from e⁻⁵ to e⁷.
2. The lemma, on a fine grid, for all N < 200.
3. The integral representation (★) for n ∈ {2, 3, 5, 8}, t ∈ {0.2, 1, 5}: agreement to 10 digits.
4. Remark 16 (finite differences): for the standard maximal-order centered stencils (still open), t·S stays positive for orders 2 to 16, even m ≤ 160, t from e⁻⁶ to e⁸ (smallest value 2.1·10⁻⁴, at large t, where the sum decays like 1/t).

## Earlier work

No published version of the paper or later resolution was found (web search; the WIAS preprint still states it as a conjecture). google-deepmind/formal-papers-2021 (arxiv/2105.07403) formalizes the paper and lists both conjectures as open, proving only the m ∈ {4, 6, 8, 10} cases. GitHub code search (arXiv id, author names) and Zenodo search found no claim. Lean: see "Lean check" at the end.

## Lean check

File: [SpectralTheta.lean](SpectralTheta.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean SpectralTheta.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** the whole result, starting from the matrices of the method: `not_positivity_preserving` covers every even m ≥ 4, every ν > 0 and every θ ≥ 0. The Fejér–Jackson inequality and the bound on the Gibbs maximum are proved too.
- **Assumed:** Nothing beyond Mathlib.
- **By hand only:** nothing in the theorem. Remark 16 of the paper (finite differences) fails as worded for some centered schemes (see [centered-fd-advection-counterexample](../centered-fd-advection-counterexample/writeup.md)) and is open for the standard maximal-order schemes.
