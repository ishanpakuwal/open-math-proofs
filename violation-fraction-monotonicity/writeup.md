# Time spent against the second law: a 2014 conjecture is false

**AI-assisted proof (Claude)**

## The question

R. García-García and D. Domínguez, *Symmetry for the duration of entropy-consuming intervals*, Phys. Rev. E 89, 052121 (2014), [arXiv:1403.2421](https://arxiv.org/abs/1403.2421).

For a small driven system, let υ be the fraction of the time during which the entropy production rate is negative. The paper proves the symmetry relation

  ln [ ρ(υ, τ) / ρᵀ(1 − υ, τ) ] = Φ(υ, τ),   Φ(υ, τ) = −ln ⟨e^(−S) | υ⟩,

where ρ and ρᵀ are the densities of υ for the process and for the transformed (here time-reversed) process. At the end of Section II it says that small υ goes with positive Φ and large υ with negative Φ, and states:

> We conjecture that Φ(υ, τ) must quite generally be a decreasing function of υ for υ ∈ [0, 1], which means that υ = 1/2 is the only zero of Φ

## The result

**The conjecture is false, already in the model the paper uses as its example**, an overdamped particle dragged by a harmonic trap V = (x − λ)²/2, dx = −(x − λ) dt + √(2T) dB, σ = λ'(λ − x)/T, if the trap is moved forward and then back instead of steadily.

Protocol: the centre λ goes from 0 to 2 during the first fifth of the time τ, then back from 2 to 1. The particle starts in equilibrium. For every temperature T and every sufficiently short τ:

1. In every band [a, b) with 1/5 < a < b ≤ 7/10, P(υ ∈ band) < e^(−3/(4T)) Pᵀ(1 − υ ∈ band). So Φ takes values below −3/(4T) in every such band, however narrow, including bands around 1/2.
2. P(υ ≥ 7/10) > Pᵀ(1 − υ ≥ 7/10). So Φ is positive somewhere above 7/10.
3. Hence Φ is not decreasing on [0, 1], and if it is continuous it has a zero strictly between 1/2 and 1.

## Why

If the protocol is fast, the particle hardly moves. Then the starting point x decides everything: S = (1/2 − x)/T, and υ is an explicit function of x. Particles starting at x < 0 gain from the outward move but lose during the whole, much longer, way back: υ = 4/5, yet S > 0. Particles starting beyond 2 resist for only a fifth of the time, υ = 1/5, yet S < 0. Time spent and entropy produced are decoupled by the speed of the protocol, so a long time against the second law can go with a positive total.

The paper also argues that Φ(1/2, τ) = 0 always. Its Eq. (36) equates two densities of S = 0 *conditioned* on υ = 1/2. The trajectory argument given there shows this for the joint densities; for the conditional ones one also needs ρ(1/2) = ρᵀ(1/2), which is the claim itself. Item 1 shows values of Φ below −3/(4T) arbitrarily close to 1/2.

## What Lean checks

`ViolationFraction.lean` (Lean 4.36.0, Mathlib v4.36.0; no `sorry`, only the standard axioms) contains the whole argument, in continuous time:

- `Particle`: the Langevin equation in integral form, for any noise with continuous paths that starts at 0, Brownian motion included, and the Gaussian equilibrium start. `Particle.ofNoise` builds the solution, so the theorems are not empty.
- `frac_tendsto`, `Particle.limit`: convergence to the particle at rest as τ → 0.
- `low_band`, `high_band`: items 1 and 2.
- `conjecture_false`: item 3, for every function Φ that satisfies the symmetry relation, written in integrated form: P(υ ∈ A) = ∫_A e^Φ dPᵀ(1 − υ) for all measurable A.
- `near_half`: values of Φ below −3/(4T) arbitrarily close to 1/2.

Taken from the paper as the model: the entropy production rate σ = λ'(λ − x)/T, its Eq. (39), and that the transformed process is the one with the protocol reversed, started in equilibrium at λ = 1.

## Simulation

`check.py` simulates the model at T = 1 and computes Φ in two independent ways, which agree. Output in `check-output.txt`. At τ = 0.02, Φ is about −1.8, −1.2, −0.8 and +0.4 on the bands from 0.1 to 0.9 (width 0.2). It still increases at τ = 1, the relaxation time of the particle, so the failure is not confined to extremely fast protocols.

## What stays open

- Whether Φ is decreasing for steady dragging, or in steady states generally. The counterexample needs a protocol whose speed changes.
- The value of Φ exactly at 1/2 for a fixed τ is not computed here.
- The symmetry relation itself, and the bounds ⟨S⟩ ≥ ⟨Φ⟩ ≥ 0, are not affected.

This is a mathematical statement about a standard model of a colloidal particle. It could be tested with optical tweezers, but nothing here is a measurement.

## Earlier claims

Searched on 27 December 2026: GitHub repositories, issues and pull requests; DataCite (Zenodo and arXiv records) by authors and topic; and the web. No earlier proof or counterexample was found. Lists of citing papers could not be opened.

## Rerun

```
lake env lean ViolationFraction.lean   # inside a Mathlib v4.36.0 checkout
python3 check.py                        # numpy, about a minute
```
