# Unconditional constants of frame expansions: the subset constant never reaches √(B/A), and the sign constant does

**AI-assisted proof (Claude)**

## Question

T. Bemrose, P. G. Casazza, V. Kaftal and R. G. Lynch, *The unconditional constants for Hilbert space frame expansions*, Linear Algebra Appl. 521 (2017) 1–18, [arXiv:1405.6656](https://arxiv.org/abs/1405.6656) (v5).

Let Φ = {φᵢ} be a frame for a Hilbert space H with optimal frame bounds A ≤ B, frame operator Sx = Σ⟨x,φᵢ⟩φᵢ, and for a subset σ of the index set let S\_σx = Σ\_{i∈σ}⟨x,φᵢ⟩φᵢ. The paper shows (its first proposition) that all three unconditional constants of the frame expansions are at most √(B/A):

- ‖S\_σx‖ ≤ √(B/A)‖Sx‖ for every σ and x (constant C\_σ);
- ‖Σ εᵢ⟨x,φᵢ⟩φᵢ‖ ≤ √(B/A)‖Sx‖ for all signs εᵢ = ±1 (constant C\_ε), and likewise with |aᵢ| ≤ 1 (constant C\_a).

It then shows (the corollary that follows) that equality for C\_σ at some x forces the frame to be tight, so that a non-tight frame in finite dimensions has C\_σ < √(B/A), and writes:

> "It is still an open question as to whether √(B/A) can be arbitrarily approached in the infinite dimensional case."

Before its second example (an infinite frame, φᵢ = eᵢ + ½eᵢ₊₁ on ℓ², where the sign ratio tends to √(B/A) along a sequence of vectors yₙ) it writes, the displayed formula being that limit of ‖Σεᵢ⟨yₙ,φᵢ⟩φᵢ‖/‖Σ⟨yₙ,φᵢ⟩φᵢ‖:

> "However, it is still an open question whether equality (rather than a limit) in (displayed formula) can be achieved with a vector x and scalars {εᵢ}ᵢ₌₁^∞ satisfying εᵢ ∈ {−1,1}, or with {aᵢ}ᵢ₌₁^∞ satisfying |aᵢ| ≤ 1 in place of εᵢ."

## Result

**Theorem 1 (subsets).** For every frame, in any real or complex Hilbert space, finite or infinite dimensional,

  ‖S\_σx‖ ≤ ((A+B)/(2√(AB))) ‖Sx‖ = ½(√(B/A) + √(A/B)) ‖Sx‖  for all σ and x.

So C\_σ ≤ ½(√(B/A) + √(A/B)), which is strictly less than √(B/A) whenever A < B. In particular **√(B/A) cannot be approached by C\_σ in infinite dimensions either**: the answer to the first question is no, uniformly in the frame.

**Theorem 2 (sharpness).** The bound is exact for every value of B/A. For B/A = 4 it is reached by the two vectors φ₁ = (1, 2), φ₂ = (1, −2) in ℝ² (S = diag(2, 8), A = 2, B = 8, both bounds optimal): with σ = {1} and x = (1/4, 1/32), ‖S\_σx‖ = (5/4)‖Sx‖ and 5/4 = (2+8)/(2√16). For a general ratio q = B/A use φ₁ = (1, √q), φ₂ = (1, −√q) and x = S⁻²φ₁, which gives C\_σ = (1+q)/(2√q).

So sup C\_σ over all frames with B/A = q is exactly (1+q)/(2√q) ≈ ½√q for large q. The paper's first example (C\_σ > ½√(B/A)) is therefore within a factor 1 + o(1) of the best possible.

**Theorem 3 (signs: equality is attained).** For the same frame φ₁ = (1, 2), φ₂ = (1, −2), x = (1, 0) and signs ε = (1, −1):

  ‖⟨x,φ₁⟩φ₁ − ⟨x,φ₂⟩φ₂‖ = ‖(0, 4)‖ = 4 = 2·‖(2, 0)‖ = √(B/A)‖Sx‖.

So equality with signs (and hence with |aᵢ| ≤ 1) can be achieved, already in ℝ². The question does not ask for infinite dimensions, so this two-dimensional example already answers it. Adding the orthogonal sum of any scaled orthonormal basis √A·eⱼ of an infinite-dimensional space keeps A, B and this equality, so equality is also attained by infinite-dimensional frames. The answer to the second question is yes.

For the specific frame of the paper's second example (φᵢ = eᵢ + ½eᵢ₊₁ on ℓ²) equality is impossible: equality in the paper's proof of the √(B/A) bound forces Sx = Ax, but ⟨Sx,x⟩ = ‖x + ½Lx‖² (L the left shift) equals ¼‖x‖² only for x = 0. So for that frame the limit is not reached. (This remark is by hand, not in Lean.)

## How it was proved

Operator form in one line: S\_σ ≤ S, so S\_σ = S^{1/2}KS^{1/2} with 0 ≤ K ≤ I, hence S\_σS⁻¹ = S^{1/2}KS^{−1/2}; by convexity in K the norm is largest at an orthogonal projection K, where S^{1/2}KS^{−1/2} is an oblique projection whose norm is 1/sin of the angle between S^{1/2}(ran K) and S^{1/2}(ker K), and the classical Wielandt inequality (the angle form of the Kantorovich inequality) bounds that cosine by (B−A)/(B+A). This gives (A+B)/(2√(AB)).

The Lean proof uses an equivalent elementary route without square roots:


Write a = S\_σx and s = Sx, and pick z with Sz = a (S is invertible for a frame).

1. ⟨a, z⟩ ≤ ⟨a, x⟩. Indeed ⟨a,z⟩ = ⟨Sz,z⟩ = Σᵢ⟨z,φᵢ⟩² ≥ Σ\_{i∈σ}⟨z,φᵢ⟩², and Σ\_{i∈σ}(⟨x,φᵢ⟩ − ⟨z,φᵢ⟩)² ≥ 0 gives Σ\_{i∈σ}⟨x,φᵢ⟩² ≥ 2⟨a,z⟩ − Σ\_{i∈σ}⟨z,φᵢ⟩² ≥ ⟨a,z⟩. Also ⟨a,x⟩ = ⟨Sz,x⟩ = ⟨z,Sx⟩ ≤ ‖z‖‖s‖.
2. ‖Sz‖² ≤ (A+B)⟨Sz,z⟩ − AB‖z‖² (the operator inequality (S−A)(B−S) ≥ 0, proved here without the spectral theorem: with u = Sz − Az, Cauchy–Schwarz for the nonnegative form ⟨(S−A)·,·⟩ and the bound ⟨(S−A)u,u⟩ ≤ (B−A)‖u‖² give ‖u‖² ≤ (B−A)⟨u,z⟩).
3. Combining: ‖a‖² ≤ (A+B)‖s‖‖z‖ − AB‖z‖² ≤ max over t of ((A+B)‖s‖t − ABt²) = (A+B)²‖s‖²/(4AB).

The constant (A+B)/(2√(AB)) is the classical Kantorovich–Wielandt constant (Kantorovich 1948; Wielandt's inequality, see Horn and Johnson, *Matrix Analysis*), and the proof is short. What is new is only its use to settle the two questions above. Numerically, 20,000 random frames (scripts/check.py) never exceed the bound; the largest ratio seen is 0.99999999.

## Lean

`lean/FrameUnconditionalConstants.lean` (Mathlib), about 5 s, no `sorry`, standard axioms only (propext, Classical.choice, Quot.sound).

- `UC.partial_frame_bound`: for any finite family φ in a finite-dimensional real inner product space with A‖x‖² ≤ Σ⟨x,φᵢ⟩² ≤ B‖x‖², 0 < A ≤ B, and any σ, x: ‖S\_σx‖ ≤ (A+B)/(2√(AB))·‖Sx‖.
- `UC.φ₀_frame`, `UC.φ₀_bounds_optimal`: φ₁ = (1,2), φ₂ = (1,−2) is a frame for ℝ² with optimal bounds 2 and 8.
- `UC.φ₀_sharp`: equality in the bound for that frame (σ = {1}, x = (1/4, 1/32)).
- `UC.φ₀_sign_equality`: ‖Σεᵢ⟨x,φᵢ⟩φᵢ‖ = √(8/2)·‖Sx‖ for ε = (1,−1), x = (1,0).

The Lean proof is complete for finite frames in finite-dimensional real spaces; the infinite-dimensional and complex cases are by hand (same proof).

**What Lean does not cover:** the infinite-dimensional and complex versions of Theorem 1 (same proof; the only extra input is the standard fact that a frame operator is bounded, self-adjoint and invertible), the general-q family in Theorem 2, and the remark on Example 5.2.

## Earlier claims

None found. We searched: OpenAlex citers of the journal and arXiv versions (Heil–Yu 2023 read, only cites the paper; Li 2020 on g-frames and Xu–Leng 2021 on fusion frames known from abstracts only, they generalise the √(B/A) bound; the companion papers Casazza–Lynch–Tremain, SampTA 2015, and Bemrose–Casazza–Lynch, SPIE 2015, known from abstracts only), GitHub issues, READMEs and code, DataCite/Zenodo, Z. He's index, MathNotSlop, isitsolved, 12fn, Toolbloxindex, kolinhuang0427 and web searches. Also searched: GitHub READMEs for the surnames Casazza, Kaftal, Bemrose and Lynch, and the KAVentures/conjectures catalogue. Unread: Lynch's 2016 Missouri thesis *Subsequences of frames and their operators* (we could not open it), which may contain more on these constants.
