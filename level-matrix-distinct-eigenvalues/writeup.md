# Rooted trees with exactly three or four distinct level eigenvalues

AI-assisted proof (Claude)

## The question

A. A. V. Dossou-Olory, *The level matrix of a tree and its spectrum* (arXiv 2309.11194, Sept 2023; Discrete Applied Mathematics, 2024). For a rooted tree T, the level matrix has (u,v) entry |ℓ(u) − ℓ(v)|, where ℓ is the distance from the root. The concluding section asks:

> **Question 1.** Can we establish explicit conditions on the number of distinct nonzero level eigenvalues for a rooted tree? Can the rooted trees having exactly k distinct level eigenvalues be characterised for any k > 3?

The same paragraph states that the rooted star is the only tree with exactly two distinct nonzero level eigenvalues. That is false: the tree with level profile (1,4,1) is a counterexample. **This was already pointed out** in Google DeepMind's formalization of the paper (github.com/google-deepmind/formal-papers-2023, folder arxiv/2309.11194, notes to `ConcludingSpectral.lean`). That repository proves the "counted with multiplicity" version, but it does not classify the trees by their number of distinct eigenvalues. I found no other follow-up work on Question 1, searching GitHub, Zenodo and the web.

**New here:**
1. Every nonzero level eigenvalue has multiplicity at most 2. This gives an exact formula and bounds for the number of distinct eigenvalues.
2. A complete list of the rooted trees with exactly 3 distinct level eigenvalues.
3. A complete list of the rooted trees with exactly 4 distinct level eigenvalues, which is the case k = 4 of the question.

## Setup

Let h = ℓ_max(T), and let n_i be the number of vertices at level i, so n_0 = 1. Call (n_0, …, n_h) the **level profile**. Let P be the n × (h+1) level-indicator matrix and D_h = (|i − j|) for 0 ≤ i, j ≤ h. Then L(T) = P D_h Pᵀ, so the nonzero spectrum of L(T) is the spectrum of D_h N, where N = PᵀP = diag(n_i). Equivalently it is the spectrum of the symmetric matrix N^{1/2} D_h N^{1/2}.

- D_h is the distance matrix of the path on h+1 vertices. It is nonsingular, with det = (−1)^h h 2^{h−1}, and has exactly one positive eigenvalue. By Sylvester's law of inertia, L(T) has exactly one positive eigenvalue, h negative eigenvalues, and 0 with multiplicity n − h − 1.
- 0 is an eigenvalue if and only if T is not a rooted path. A rooted path means profile (1,1,…,1).
- The level spectrum depends only on the profile.

## Lemma 1: nonzero eigenvalues have multiplicity at most 2

Let μ ≠ 0 and D_h N y = μ y. The second difference in i of |i − j| is 2δ_ij, so for 1 ≤ i ≤ h−1:

  μ (y_{i+1} − 2y_i + y_{i−1}) = 2 n_i y_i.     (R)

So y is determined by (y_0, y_1). The eigenspace therefore has dimension at most 2. ∎

The h+1 eigen-equations are equivalent to the following set: (R), the equation at i = 0, which is μ y_0 = Σ_j j n_j y_j, and the difference of the equations at i = 1 and i = 0, which is μ(y_1 − y_0) = 2y_0 − Σ_j n_j y_j. The transformation between the two sets is triangular. So **μ is a double eigenvalue if and only if the two boundary equations hold for both solutions of (R)**, the one starting (1,0) and the one starting (0,1). That gives four polynomial conditions on (μ, n_1, …, n_h). check.py builds them as `Bmat`.

**Corollary.** Let δ(T) be the number of distinct level eigenvalues and d(T) the number of double negative eigenvalues. Then

  δ(T) = h + 1 + [T is not a rooted path] − d(T),

and therefore 1 + ⌈h/2⌉ + [not a path] ≤ δ(T) ≤ h + 2.

## Lemma 2: lmax = 2

Take profile (1, a, b). The two negative eigenvalues coincide at μ only if N^{1/2}D_2N^{1/2} − μI has rank 1, that is, N^{1/2}D_2N^{1/2} = μI + c vvᵀ. The zero diagonal forces all v_i² to be equal. Then the off-diagonal entries √a, √(ab) and 2√b must all have the same absolute value. This gives b = 1 and a = 4, with spectrum 4 and −2 (double). So **(1,4,1) is the only profile with lmax = 2 that has a repeated eigenvalue.**

## Lemma 3: lmax = 3 never has a repeated eigenvalue

For profile (1, A, B, C), a Gröbner basis of the double-eigenvalue conditions together with μs = 1 (computed in check.py) is:

  B = −2μ − 3,  A = −3C − 2μ,  C(2μ + 6) = −μ(μ + 2).

- μ = −3 is impossible, since it would force 0 = −3.
- B ≥ 1 forces μ ≤ −2. Then C > 0 forces μ < −3.
- Write b = B, so μ = −(b+3)/2. As μ < −3, we have b > 3. The third and second relations give C = (b+3)(b−1)/(4(b−3)) and A = (b+3)(b−9)/(4(b−3)).
- A > 0 forces b > 9.
- C − A = 2(b+3)/(b−3) = 2 + 12/(b−3) is an integer, so b − 3 divides 12. With b − 3 > 6 this leaves only b = 15.
- For b = 15, C = 18·14/48 = 21/4 is not an integer. ∎

## Lemma 4: lmax = 4 with two double eigenvalues forces the profile (1,1,6,1,1)

For profile (1, A, B, C, D) the Gröbner basis contains

  Bμ + 3Dμ + 8D + 2μ² + 3μ = 0,  2C(3Dμ + 8D + μ² + 3μ) = −μ(6Dμ + 16D + μ² + 2μ),  2A = 6CD + 2Cμ + 6Dμ + μ² − 2μ.

- **Degenerate case.** If 3Dμ + 8D + μ² + 3μ = 0, the second equation forces μ = −4 and D = 1, and then A = −C < 0. That is impossible.
- **Generic case.** Otherwise A, B and C are rational functions of (μ, D). Suppose two different values μ₁ ≠ μ₂ give the same profile.
  - Equating the B-values gives D = μ₁μ₂/4.
  - Equating the A-values and the C-values, written in p = μ₁ + μ₂ and q = μ₁μ₂ (q ≠ 0), gives two conics. Their only intersections with q ≠ 0 are (p, q) = (−6, 4) and (−5, 4).
  - (−5, 4) means μ = −1, −4 with D = 1, which is the degenerate case above, so it is impossible.
  - (−6, 4) means μ = −3 ± √5, D = 1, A = C = 1 and B = 6. ∎

The spectrum of (1,1,6,1,1) is 12, −3 ± √5 (each double) and 0⁵.

## Theorems

**Theorem A (k ≤ 3).** δ(T) = 1 only for the one-vertex tree, and δ(T) = 2 only for P_2. **δ(T) = 3 if and only if T is one of:**
- a star rooted at its centre (profile (1, m), m ≥ 2);
- the path P_3 rooted at an end (profile (1,1,1));
- the 6-vertex tree with profile (1,4,1): a root with 4 children, one of which has a child.

*Proof.* For a non-path, the Corollary requires the h negative eigenvalues to coincide. If h ≥ 3, multiplicity ≤ 2 rules this out. If h = 1 it is a star. If h = 2, Lemma 2 gives (1,4,1). A path P_n has n distinct eigenvalues for n ≤ 8 (exact check), and for n ≥ 6 the Corollary gives δ ≥ 1 + ⌈(n−1)/2⌉ ≥ 4. ∎

**Theorem B (k = 4).** **δ(T) = 4 if and only if T is one of:**
- the path P_4 rooted at an end;
- any tree with lmax = 2 other than the (1,4,1) tree and the path P_3 rooted at an end (profile (1,1,1));
- the 10-vertex tree with profile (1,1,6,1,1): root – one child – six grandchildren, one of which starts a further path of two more vertices.

*Proof.* For a non-path, δ = 4 requires exactly two distinct negative eigenvalues among h, each of multiplicity at most 2, so 2 ≤ h ≤ 4.
- h = 2: every non-path profile except (1,4,1) works (Lemma 2). The only depth-2 path, P_3 rooted at an end, has 3 distinct eigenvalues (Theorem A).
- h = 3: three negative eigenvalues would need a double, which Lemma 3 rules out.
- h = 4: two doubles are needed, and Lemma 4 gives the profile (1,1,6,1,1).

For paths, P_4 has 4 simple eigenvalues. P_5 through P_8 have simple spectra, and for n ≥ 8 the bound gives δ ≥ 5. The level spectrum depends only on the profile, so the statement covers every rooted tree of depth 2 (a depth-2 profile can have several trees). The profiles (1,1,1,1) and (1,1,6,1,1) are each realised by exactly one rooted tree. ∎

For general k, the Corollary reduces Question 1 to deciding which profiles have double eigenvalues, and Lemma 1 gives an explicit polynomial test for that. Doubles become common for larger h: for example (1,7,4,3,3) and many profiles with h = 5 have the double eigenvalue −2. A clean description of those families is left open.

## What was checked, and how

- **Lean 4 / Mathlib:** both theorems are proved in full in `LevelClassification.lean`; see the last section. An earlier file, `LevelSpectrum.lean` (no `sorry`, standard axioms only), checks the two special spectra:
  - For (1,4,1): the identity L³ − 2L² − 8L = 0, so every eigenvalue lies in {0, 4, −2}, together with explicit eigenvectors for 4, 0 and two independent ones for −2.
  - For (1,1,6,1,1): the identity L⁴ − 6L³ − 68L² − 48L = 0, so every eigenvalue is a root of x(x−12)(x²+6x+4), together with explicit eigenvectors for 12, 0 and −3 + s, where s² = 5 (the same proof covers −3 − √5).
- **check.py and check_output.txt:**
  - the Gröbner bases and the conic intersection;
  - exact characteristic polynomials;
  - simple spectra of P_2 to P_8;
  - an exhaustive floating-point check over all level profiles with n ≤ 22, confirming multiplicity ≤ 2 and Theorems A and B (0 violations).

## Lean check

File: [LevelClassification.lean](LevelClassification.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean LevelClassification.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** Theorems A and B in full. `theoremA` and `theoremB` characterise the rooted trees with exactly three and exactly four distinct level eigenvalues by their level profiles, for actual trees and graph distances. `mult_le` is Lemma 1, and `bounds` is its corollary, including the value for paths.
- **Assumed:** nothing beyond Mathlib.
- **By hand only:** nothing in Theorems A and B.
