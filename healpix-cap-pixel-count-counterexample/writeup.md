# HEALPix: a spherical cap can meet more than 2^(3+ℓ) pixels (Conjecture 1 of Ferizović–Hofstadler–Mastrianni is false)

**AI-assisted proof (Claude)**

## Source

D. Ferizović, J. Hofstadler and M. Mastrianni, *The spherical cap discrepancy of HEALPix points*, arXiv:2203.07552 (March 2022). A journal version appeared in Proc. Steklov Inst. Math. (2023); I could not read it.

The paper proves D(H_N) ≤ (2(5+√2)/√3) N^{-1/2} + 1000 N^{-1} for the N = 12·4^ℓ HEALPix pixel centres. The constant comes from a bound I_{H_N} ≤ 4(5+√2)·2^ℓ + 1000, where I_{H_N} is the largest number of HEALPix pixels intersected by (the boundary of) one spherical cap. They write that the constant "could be improved to 4/√3 … This would follow from the proof technique used later and from the following conjecture."

> **Conjecture 1.** I_{H_N} = 2^{3+ℓ}, where N = 12·4^ℓ.

The value 2^{3+ℓ} = 8·N_side is what a great circle through the poles gives: each half-meridian crosses 4·N_side pixels.

## Result

**Conjecture 1 is false for every ℓ ≥ 0.** At each resolution there is a great circle that passes through the interiors of at least 2^{3+ℓ} + 2 pixels. The proof is at the end, in the section "Lean check", and is completely formalized.

For ℓ ≤ 8, explicit caps were also found by computer. From ℓ = 3 on they do better than this bound. Their boundary circles pass through the interiors of this many pixels:

| ℓ | N_side | conjectured 8·N_side | pixels met (certified) | ratio to N_side |
|---|---|---|---|---|
| 0 | 1 | 8 | 10 | 10.0 |
| 1 | 2 | 16 | 18 | 9.0 |
| 2 | 4 | 32 | 34 | 8.5 |
| 3 | 8 | 64 | 70 | 8.75 |
| 4 | 16 | 128 | 139 | 8.69 |
| 5 | 32 | 256 | 278 | 8.69 |
| 6 | 64 | 512 | 552 | 8.63 |
| 7 | 128 | 1024 | 1100 | 8.59 |
| 8 | 256 | 2048 | 2196 | 8.58 |

The caps are C = {x ∈ S² : ⟨x, w⟩ ≥ t}:
- For ℓ = 0, 1, 2 they are hemispheres (t = 0) with integer normals w = (3,3,4), (4,1,2) and (4,2,3) (signs as in verify.py).
- For ℓ ≥ 3 they are near-great circles whose normal is close to a direction (±1, ±1, ±1)/√3, i.e. tilted into the "diagonal" of the base pixels.
- The normals and offsets are listed in verify.py.

A pixel whose interior contains a point of ∂C meets C and is not contained in C. So it is "intersected by the cap" under either reading of the definition (meets ∂C, or meets C without lying inside it). The counts are therefore lower bounds for I_{H_N} under both readings.

**Smallest case, ℓ = 0.** HEALPix has 12 base pixels: 4 around the north pole, 4 on the equator and 4 around the south pole. The great circle with normal (3,3,4)/√34 meets 10 of the 12. The value 8 would require every circle to miss at least 4 base pixels.

## Hand proof for N_side = 1 (no software needed)

**Base pixels.** Use the HEALPix projection x = φ and, in the equatorial zone |z| ≤ 2/3, y = (3π/8)z. There the 12 base pixels are open squares, tilted 45°, with half-diagonal π/4:
- north pixels 0 to 3, centred at (φ, z) = (45° + 90°k, 2/3);
- equatorial pixels 4 to 7, centred at (90°k, 0);
- south pixels 8 to 11, centred at (45° + 90°k, −2/3).

So, for |z| ≤ 2/3:
- a point lies in the interior of equatorial pixel 4+k iff |φ − 90°k|/45° + (3/2)|z| < 1;
- it lies in north pixel k iff |φ − (45° + 90°k)|/45° + (3/2)|z − 2/3| < 1, and in south pixel 8+k likewise with z + 2/3.

For z > 2/3 (z < −2/3), the point lies in north pixel k (south pixel 8+k) iff 90°k < φ < 90°(k+1).

**Ten points.** All ten satisfy 3x + 3y + 4z = 0, so they lie on the great circle bounding the hemisphere C = {3x+3y+4z ≥ 0}. Each is given before normalisation.

| point | φ | z | test | pixel |
|---|---|---|---|---|
| (4, 0, −3) | 0° | −0.6 | 0 + 0.9 < 1 | 4 |
| (0, 4, −3) | 90° | −0.6 | 0 + 0.9 < 1 | 5 |
| (−4, 0, 3) | 180° | 0.6 | 0 + 0.9 < 1 | 6 |
| (0, −4, 3) | 270° | 0.6 | 0 + 0.9 < 1 | 7 |
| (−2, −2, 3) | 225° | 3/√17 ≈ 0.728 > 2/3 | quadrant 180°–270° | 2 |
| (2, 2, −3) | 45° | −0.728 < −2/3 | quadrant 0°–90° | 8 |
| (−68, 32, 27) | 154.80° | 27/√6377 ≈ 0.3381 | 19.80/45 + 1.5·0.3286 = 0.933 < 1 | 1 |
| (32, −68, 27) | 295.20° | 0.3381 | 0.933 < 1 | 3 |
| (68, −32, −27) | 334.80° | −0.3381 | 0.933 < 1 | 11 |
| (−32, 68, −27) | 115.20° | −0.3381 | 0.933 < 1 | 9 |

(Here φ = 180° − arctan(32/68) = 154.80°, and the other three angles follow by symmetry.)

So ∂C passes through the interiors of 10 distinct base pixels, and I_{H_12} ≥ 10 > 8 = 2^{3+0}. Conjecture 1 fails already at ℓ = 0. An independent count by direct use of the projection formulas, without healpy, also reproduced all nine table entries.

## How the counts are certified (verify.py)

- Points are sampled densely on the circle, with at least 4000·N_side points and never fewer than 200,000.
- Each point is mapped to its pixel with the reference HEALPix implementation (healpy `vec2pix`).
- A pixel is counted only if some sample point on the circle stays in the same pixel when it is moved by 10⁻⁸ in each of the six coordinate directions. So that point lies in the pixel's interior, at a distance from its boundary seven orders of magnitude larger than the floating-point error.
- Each counted pixel therefore genuinely contains a point of ∂C in its interior. Pixels the sampling might miss can only make the true number larger.

How the examples were found: random search over caps followed by local hill-climbing on (w, t), for N_side up to 64. For ℓ = 6, 7, 8 the same cap was reused.

## What this means for the paper's programme, and what stays open

- The constant 4/√3 in the discrepancy bound cannot be obtained from Conjecture 1, at least not in its stated exact form.
- For the fixed cap used at ℓ = 6, 7, 8, the ratio (pixels met)/N_side is 8.625, 8.594, 8.578. The differences roughly halve, which suggests a limit of about 8.56.
- So numerically I_{H_N} ≥ c·2^ℓ with c ≈ 8.56 > 8 for all large ℓ, and even the asymptotic version I_{H_N} ∼ 8·2^ℓ appears false. This asymptotic statement is **not proved here**: the proof for every ℓ gives 2 pixels more than 8·2^ℓ, not a larger multiple of 2^ℓ, and the larger counts are certified only for the nine cases in the table.
- The true asymptotic constant lim I_{H_N}/2^ℓ, which lies somewhere between 8.56 and the paper's proven 4(5+√2) ≈ 25.7, is open. So is the best constant attainable in the discrepancy bound by this method.

## Prior-art check (2026-12-26)

- No GitHub pull request mentions 2203.07552.
- No Zenodo record found (searched "HEALPix" + "cap discrepancy").
- Web search finds only the paper itself and its journal listing.
- The journal version was not readable from here (KU Leuven repository blocked), so I could not check whether the conjecture was changed there.

## Lean check

`Healpix.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound).

* **Checked:** Conjecture 1 is false **for every ℓ = 0, 1, 2, …**, not only for ℓ ≤ 8: at each resolution some great circle meets at least 2^(3+ℓ) + 2 pixels (`many`, `conjecture_false`). This holds for all three readings of "intersected": the closed pixel meets the boundary circle, the interior of the pixel meets it, or the pixel meets the cap without lying inside it.
* **Definitions used:** the paper's own parametrization γ(φ, θ) and projection Γ. A pixel is the preimage under Γ of a square of the grid (Definition 1 of the paper). In the equatorial belt, the grid lines are also checked to be the paper's curves m^e_j and p^e_j (`belt_m`, `belt_p`).
* **Assumed:** nothing.
* **Not in Lean:** the exact counts in the table, which for ℓ ≥ 3 are larger than 2^(3+ℓ) + 2 and rest on `verify.py`, and the numerical remarks about the limit 8.56. The bound proved here exceeds 8·2^ℓ by 2, so it does not settle the asymptotic version.

**The proof for every ℓ.** Write L = 2^ℓ, u = 2φ/π and Γ = (x, y), and use the grid coordinates n = L(2(x+y) + 1/2) and m = L(2(x−y) + 1/2). A pixel is a cell of the integer grid in the (n, m) plane, and one full turn adds 4L to both coordinates.

1. *The circles.* Take the great circles λx + λy + z = 0 with 7/10 < λ < 4/5 (λ = 3/4 is the normal (3,3,4) used above). All of them pass through the equator at longitudes 135° and 315°, that is u = 3/2 and u = 7/2. At these points four base pixels meet.
2. *Avoiding corners.* Between u = 3/2 and u = 7/2, a given corner of the grid lies on at most one circle of the family. There are countably many corners and uncountably many λ, so some λ gives a circle that passes through no corner there.
3. *One half of the circle.* For this λ, (n, m) is a continuous path on 3/2 ≤ u ≤ 7/2. The circle is steep at u = 3/2 (its slope beats the slope of the grid lines because λ > 4√2/(3π) ≈ 0.600), so just after u = 3/2 it lies in the cell (2L, 2L−1). By the symmetry u ↦ 5 − u, just before u = 7/2 it lies in the cell (4L, 4L−1).
4. *Counting.* A path that avoids corners changes the sum of the two cell coordinates by 1 at a time, so every sum from 4L − 1 to 8L − 1 occurs. This gives 4L + 1 different pixels.
5. *The other half.* The antipodal map gives 4L + 1 more pixels, with cells (m + 2L, n + 2L). They differ from the first ones: only the two extreme sums coincide after a full turn, and there the cells are different. In total 8L + 2 = 2^(3+ℓ) + 2 pixels.
