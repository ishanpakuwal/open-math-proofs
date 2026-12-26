# The temporal Tsirelson bound for divisible quantum dynamics

**AI-assisted proof (Claude)**

## The question

Bell's inequality limits how strongly the results of two distant measurements can be correlated in classical physics. The limit is 2. Quantum theory can exceed it, but only up to Tsirelson's bound 2√2.

T. Le, F. A. Pollock, T. Paterek, M. Paternostro and K. Modi, "Divisible quantum dynamics satisfies temporal Tsirelson's bound", J. Phys. A 50 (2017), arXiv:1510.04425, study the same quantity for one system measured at two different times. Alice measures at time t₁ or t₂, and Bob later at t₃ or t₄. Between these times the system evolves by quantum channels Λ_A (t₁ to t₂), Λ_E (t₂ to t₃) and Λ_B (t₃ to t₄). That the channels do not depend on what was measured is called divisibility. With E_ij the average product of the ±1 results at times t_i and t_j, the temporal Bell function is

  B = E₁₃ + E₁₄ + E₂₃ − E₂₄.

For a qubit the paper makes two conjectures, both supported by numerical optimisation:

1. **Quantum bound.** B ≤ 2√2 for all channels Λ_A, Λ_E, Λ_B. (Their Theorem 3 treats the case where Λ_B is unital, that is, keeps the maximally mixed state fixed.)
2. **Classical bound.** −2 ≤ B ≤ 2 if the initial state is maximally mixed and Λ_E is entanglement-breaking. (Their Proposition 2 treats the case where Λ_A is unital.)

## Result

**Conjecture 1 is true, in every finite dimension.** |B| ≤ 2√2 for all channels, all initial states and all projective ±1 measurements. The dimension may even change from one time to the next.

**Conjecture 2 is false.** An explicit qubit example has B = (1 + √10)/2 ≈ 2.081. By numerical search the true maximum is about 2.0998. This contradicts the paper's constrained numerical optimisation, which reported a maximum of 2 in this setting.

These are mathematical statements about quantum theory. They say what experiments of this kind can show if quantum theory is right.

## Proof of the quantum bound

Write ρ for the initial state and ρ′ = Λ_A(ρ). Let A₁, A₂, B₁, B₂ be the measured observables, so each is Hermitian with square 1. Let Λ† be the dual map of a channel, defined by tr(Y Λ(X)) = tr(Λ†(Y) X).

**Correlations.** Measuring A on a state σ, with projectors P± = (1 ± A)/2, gives P₊σP₊ − P₋σP₋ = (Aσ + σA)/2. So if the later evolution is Λ and Bob measures B, the correlation is ½ tr σ(AZ + ZA) with Z = Λ†(B).

**The Bell function.** Put Y₁ = Λ_E†(B₁) and Y₂ = Λ_E†(Λ_B†(B₂)). These are Bob's two observables carried back to time t₂. Let W = Λ_A†(Y₁ + Y₂). Then

  B = ½ tr ρ(A₁W + WA₁) + ½ tr ρ′(A₂(Y₁ − Y₂) + (Y₁ − Y₂)A₂).

This is where divisibility is used: the same Y₁ and Y₂ appear in both terms.

**Two inequalities.**

- For a state σ, an observable A with A² = 1 and a Hermitian Z, the mean of (√2·A − Z)² is not negative. So √2 tr σ(AZ + ZA) ≤ 2 + tr σZ².
- Kadison–Schwarz: for a channel Λ and Hermitian Y, Λ†(Y)² ≤ Λ†(Y²).

**Putting them together.** The first inequality, applied to both terms of B, gives

  2√2 · B ≤ 4 + tr ρW² + tr ρ′(Y₁ − Y₂)².

By Kadison–Schwarz, tr ρW² ≤ tr ρ′(Y₁ + Y₂)². The sum of the two squares is 2 tr ρ′(Y₁² + Y₂²). By Kadison–Schwarz again, Y₁² ≤ 1 and Y₂² ≤ 1, so this is at most 4. Hence 2√2 · B ≤ 8, that is, B ≤ 2√2. Changing the signs of A₁ and A₂ changes B to −B, which gives the lower bound. ∎

The bound is reached already without any evolution, as the paper recalls.

## Counterexample to the classical bound

Everything is a qubit, and the initial state is maximally mixed.

- Λ_A: measure in the basis |0⟩, |1⟩. After result 0 prepare |0⟩, after result 1 prepare |+⟩ = (|0⟩ + |1⟩)/√2.
- Λ_E: complete dephasing, that is, measure in the basis |0⟩, |1⟩ and keep the result. This is entanglement-breaking.
- Λ_B: reset to |1⟩.
- Observables: A₁ = B₁ = B₂ = σ_z and A₂ = (3σ_z + σ_x)/√10.

The correlations, one at a time:

- Λ_A turns result 0 at t₁ into |0⟩ and result 1 into |+⟩. Bob's results at t₃ then have means 1 and 0, so E₁₃ = ½(1 − 0) = ½.
- At t₄ Bob always finds −1. Alice's result at t₁ has mean 0, so E₁₄ = 0.
- At t₂ the state is ρ′ = ½|0⟩⟨0| + ½|+⟩⟨+|, so tr ρ′σ_z = ½ and tr ρ′σ_x = ½.
- E₂₃ = ½ tr ρ′(A₂σ_z + σ_zA₂) = 3/√10.
- E₂₄ = −tr ρ′A₂ = −(3/2 + 1/2)/√10 = −2/√10.

Together B = ½ + 5/√10 = (1 + √10)/2 ≈ 2.081 > 2.

**Why it works.** The initial state is maximally mixed, but Λ_A is not unital, so the state at t₂ is not. That bias is the resource which the paper already identifies when the initial state itself is biased.

**The largest value.** Numerical optimisation over all channels Λ_A, all measure-and-prepare channels Λ_E with four outcomes, and all ±1 measurements gives 2.0997976. This is the maximum of sin δ sin θ + √(1 + cos²δ + 2 cos δ cos θ), at δ = 45° and θ ≈ 56.5°. We have not proved that it is the maximum.

## What Lean checks

`TemporalTsirelson.lean` (Lean 4.36.0, Mathlib 4.36.0) has no `sorry`, uses only the standard axioms and assumes nothing else.

- `temporal_tsirelson`: |B| ≤ 2√2 for all channels, all states and all projective ±1 measurements, in all finite dimensions.
- `bell_value`: the example has B = (1 + √10)/2.
- `classical_bound_false`: Conjecture 2 is false.

In Lean, a channel is given by its Kraus operators, and an entanglement-breaking channel is one with Kraus operators of rank at most one. These are the standard equivalent descriptions. The correlations are defined by the measurement itself: project, evolve, measure again.

## Numerical check

`check.py` simulates the protocol step by step. Over random and optimised channels in dimensions 2 and 3, B never exceeds 2√2, and for qubits the optimisation reaches it. It also reproduces the counterexample and the value 2.0997976.

## Earlier work

We found no earlier proof or counterexample on arXiv, Zenodo (deleted records included) or GitHub (searched on 26 December 2026). We read the arXiv version of the paper (v2, January 2017), not the journal version. For unitary evolution the paper credits the bound to S. Taylor and others (2004) and T. Fritz (2010).

## Not covered

- Measurements that are not projective.
- Infinite-dimensional systems.
- A proof of the exact maximum in the setting of Conjecture 2.
