# An exponential potential that is exactly invisible from both sides

**AI-assisted proof (Claude)**

## The question

A thin layer of optical material with balanced gain and loss can be described by the potential

v(x) = z e^(−2ik₀x) for 0 ≤ x ≤ L, and v(x) = 0 elsewhere, with k₀ = πm/L, m = 1, 2, 3, …

This is the standard model of "unidirectional invisibility": light from one side passes almost as if the layer were not there, while light from the other side is reflected. Mostafazadeh (arXiv:1605.06292, J. Phys. A 49 (2016) 445302) solved the scattering problem exactly with Bessel functions and asked when the layer is **exactly** invisible.

The answer in the paper depends on an unproved statement:

**Conjecture 1.** For real ν > 0, the Bessel functions J_(ν+1) and J_(1−ν) have no common zeros other than 0.

Assuming it, the paper derives **Theorem 2**: the potential is invisible from both sides at wavenumber k if and only if k is an integer multiple of π/L but not of k₀. The author notes that if the conjecture is false, there are exceptional two-sided invisible configurations and the "only if" part no longer holds.

## Answer

**Conjecture 1 is false, and the exceptional configurations exist.** For example,

ν = 1.1352822849…, x = 5.3067511698…

is a common zero of J_(ν+1) and J_(1−ν). So the potential with z = x²k₀² ≈ 28.16 k₀² is exactly invisible from both sides at k = νk₀, for every number of periods m, although k is not an integer multiple of k₀, and for m = 1 not an integer multiple of π/L. A wave of that wavenumber crosses the layer from either side with no reflection and no change of amplitude or phase.

There are infinitely many common zeros with 1 < ν < 2 (see below).

This is an exact statement about the standard model, not a proposal for a device. In the optical reading, the example needs a permittivity amplitude of about 21.85 and a permittivity of about −20.85 at the edge of the layer. That is far from ordinary weakly modulated material.

## Why the conjecture fails

Follow the zeros while ν grows from 1 to 2. Write j(μ,k) for the k-th positive zero of J_μ. For orders μ > −1 these zeros increase continuously with μ.

- The k-th zero of J_(ν+1) moves up from j(2,k) to j(3,k).
- The (k+1)-th zero of J_(1−ν) moves down from j(0,k+1) towards j(1,k), because J_(−1) = −J_1 and the first zero of J_(1−ν) goes to 0.

At ν = 1 the first is below the second, since j(2,k) < j(0,k+1) (the zeros of J_0 and J_2 interlace). Near ν = 2 the first is above the second, since j(3,k) > j(1,k). So they meet, exactly once for each k = 1, 2, 3, …. This gives infinitely many common zeros. The first four are

| ν | x |
|---|---|
| 1.13528228 | 5.30675117 |
| 1.08045254 | 8.52718664 |
| 1.05745042 | 11.70123196 |
| 1.04471508 | 14.86065163 |

## Why the layer is then invisible

Put t = z/(4k₀²), W(x) = t e^(−2ik₀x) and F(b, w) = Σ (−w)^n / (n! b(b+1)⋯(b+n−1)). For k = γk₀ the functions

ψ±(x) = e^(±ikx) F(1∓γ, W(x))

solve −ψ'' + vψ = k²ψ inside the layer. Over the layer, W makes m full turns, so F takes the same value at both ends. The derivative of F(b, w) in w is −F(b+1, w)/b. If F(2∓γ, t) = 0, then ψ± has at both ends the same ratio ψ'/ψ = ±ik as the plane wave e^(±ikx). After dividing by F(1∓γ, t), which is not 0, it joins the plane wave smoothly at both ends. So the plane wave continues behind the layer with the same amplitude and phase.

Finally, F(2+γ, x²/4) and F(2−γ, x²/4) are J_(γ+1)(x) and J_(1−γ)(x) up to nonzero factors. So a common zero gives both conditions at once.

## What Lean checks

`TwoSidedInvisibility.lean` (Lean 4.36.0, Mathlib v4.36.0) proves, with nothing assumed:

- `conjecture1_false`: there are ν with 1 < ν < 2 and x > 0 with J_(ν+1)(x) = J_(1−ν)(x) = 0, where J is defined by its power series with the Gamma function;
- `exists_invisible`: there are γ in [1.13, 1.14] and t in [6.9, 7.2] such that for every k₀ > 0 and every m ≥ 1, the potential 4tk₀² e^(−2ik₀x) on [0, mπ/k₀] is invisible from both sides at k = γk₀. Here "invisible" means that the Schrödinger equation has solutions on the whole line that equal e^(ikx), respectively e^(−ikx), outside the layer;
- `theorem2_only_if_false`: the "only if" part of Theorem 2 fails.

The existence proof brackets the common zero with exact rational arithmetic and then uses the intermediate value theorem along the curve of zeros. The file compiles without `sorry` and uses only the standard axioms (propext, Classical.choice, Quot.sound).

The statement that there are infinitely many common zeros is proved by hand above, using known facts about Bessel zeros, and is not in the Lean file.

`check.py` finds the zeros separately, and integrates the wave equation across the layer directly: at the exceptional wavenumber both reflection amplitudes and T − 1 are below 10⁻⁹ in size, while at k = (ν + 0.05)k₀ the reflection amplitudes are about 0.17 and 0.14.

## Earlier work

It is known that Bessel functions of unrelated orders can share zeros (Benton and Knoble, Math. Comp. 32 (1978) 533–535, give an example), and Pálmai's interlacing theorem, as quoted in arXiv:2310.13542, says that zeros of J_μ and J_ν with μ, ν > −1 interlace only when |μ − ν| ≤ 2. So the behaviour behind the counterexample fits known results. The pair J_(ν+1), J_(1−ν), the failure of this conjecture, and the resulting two-sided invisibility were not found in any earlier source. Searched on 26 December 2026: arXiv, GitHub, DataCite (which includes deleted Zenodo records) and the web. The arXiv version of the paper was read, not the journal version.
