# The best quantum trade-off in noisy state discrimination

**AI-assisted proof (Claude)**

## The question

D. Schmid and R. W. Spekkens, "Contextual advantage for state discrimination", Phys. Rev. X 8, 011015 (2018), arXiv:1706.04588, study how well two quantum states can be told apart when the experiment is noisy. Three numbers describe the experiment:

- s, the success rate for telling the two states apart,
- c, the confusability: how often one state passes the test for the other,
- ε, the noise: how often a state fails its own test.

They find a qubit experiment with success rate (their equation 36)

  s = ½ (1 + √( 1 − ε + 2√(ε(1−ε)c(1−c)) + c(2ε−1) )),

and write: "It is an open question whether Eq. (36) is the optimal tradeoff that quantum theory allows. We conjecture that it is optimal for pairs of states in a 2-dimensional Hilbert space." (The arXiv text prints c(c−1) under the inner root. That makes the root imaginary, and c(1−c) is meant.)

## Result

**The conjecture is true, and it holds in every finite dimension, not only for qubits.**

**Theorem.** Let ρ₁, ρ₂, σ₁, σ₂ be density matrices of any finite size with ½ρ₁ + ½σ₁ = ½ρ₂ + ½σ₂, and let E₁, E₂, E be effects (0 ≤ E ≤ 1) giving the probabilities of Table II of the paper:

| | ρ₁ | ρ₂ | σ₁ | σ₂ |
|---|---|---|---|---|
| E₁ | 1−ε | c | ε | 1−c |
| E₂ | c | 1−ε | 1−c | ε |
| E | s | 1−s | 1−s | s |

Then s is at most (36). Conversely, for all 0 ≤ ε ≤ 1 and 0 ≤ c ≤ 1, a qubit reaches every s from 1 − (36) to (36).

So a triple (s, c, ε) is possible in quantum theory exactly when it is possible with a qubit, and the set of such triples is given exactly.

This is a mathematical statement about quantum theory. It says what any experiment of this kind can show if quantum theory is right. It is not a new claim about nature.

## What was known

- A. Tavakoli, E. Zambrini Cruzeiro, R. Uola and A. A. Abbott, "Bounding and simulating contextual correlations in quantum theory", PRX Quantum 2 (2021), arXiv:2010.04751, tested (36) by computer. Their semidefinite programs, which are valid in every dimension, agree with (36) to within 10⁻⁵ on a grid with spacing 0.01. So the answer was already known numerically, and the credit for that is theirs. What is added here is an exact proof for all values.
- We found no earlier proof on arXiv, in GitHub issues, pull requests and code, or on Zenodo (searched on 26 December 2026). Work published elsewhere could have been missed.

## Proof of the upper bound

**Angles.** Let α, β in [0, π] with cos α = 1 − 2ε and cos β = 2c − 1. Put a = (α+β)/2, δ = (β−α)/2 and S = 2s − 1. Since cos(α+β) = 1 − 2 sin²a, and sin α sin β = 4√(ε(1−ε)c(1−c)), equation (36) is the same as S = sin a. So we must show S ≤ sin a.

**Operators.** Let B = 2E₁ − 1 and D = 2E − 1, so B² ≤ 1 and D² ≤ 1. The table says that B has mean cos α, cos β, −cos α, −cos β and D has mean S, −S, −S, S in ρ₁, ρ₂, σ₁, σ₂.

**Main case, 0 < α, β < π.** Then cos δ > 0. Put p = cos a / cos δ, q₁ = sin α / cos δ, q₂ = sin β / cos δ, with q₁, q₂ > 0. The mean of a square is not negative, so

- (1) 0 ≤ tr ρ₁(1 − pB − q₁D)² + tr σ₁(1 + pB + q₁D)²,
- (2) 0 ≤ tr ρ₂(1 − pB + q₂D)² + tr σ₂(1 + pB − q₂D)².

Let X be the mean of BD + DB in ρ₁ + σ₁, which is also its mean in ρ₂ + σ₂ because the two sums are equal. Using B² ≤ 1 and D² ≤ 1, the inequalities become

- (1′) 0 ≤ 2 − 4p cos α − 4q₁S + 2p² + 2q₁² + p q₁ X,
- (2′) 0 ≤ 2 − 4p cos β − 4q₂S + 2p² + 2q₂² − p q₂ X.

Take q₂ times (1′) plus q₁ times (2′). The unknown X cancels. The remaining terms without S add up to 8q₁q₂ sin a, by the identity

 q₂(2 − 4p cos α + 2p² + 2q₁²) + q₁(2 − 4p cos β + 2p² + 2q₂²) = 8 q₁q₂ sin a,

which follows from α = a − δ, β = a + δ and sin² + cos² = 1. Hence 0 ≤ 8q₁q₂(sin a − S), so S ≤ sin a.

**Edge cases** (ε or c equal to 0 or 1). Replace B by (1−t)B with 0 < t < 1. All conditions used above still hold, with cos α and cos β multiplied by 1 − t, so both angles are strictly between 0 and π. The main case gives the bound for each t, and t → 0 finishes it by continuity. ∎

The argument is of the same type as Tsirelson's proof of the quantum bound for Bell's inequality. Only the measurements E₁ and E are used.

## The bound is reached

Take qubit states in one plane of the Bloch sphere, at angles 0 for ρ₁, α+β for ρ₂, and the opposite points for σ₁ and σ₂. Each opposite pair adds up to the identity, so the equal-mixture condition holds. Take E₁ and E₂ as the projections at angles α and β, and E as the effect at angle a − π/2, with sharpness r in [−1, 1]. The table then holds with 2s − 1 = r sin a, which gives every value in the stated range.

## What Lean checks

`NoisyDiscrimination.lean` (Lean 4.36.0, Mathlib 4.36.0) covers all of the above, with no `sorry` and only the standard axioms:

- `upper`: the bound in every finite dimension,
- `realizable_iff`: the exact set of qubit triples (s, c, ε),
- `realizable_qubit`: higher dimensions add nothing,
- `conjecture`: (36) is the largest qubit value for ε ≤ c ≤ 1 − ε.

The definition `Realizable` contains the equal-mixture condition and all twelve entries of Table II.

## Numerical check

`check.py` confirms that the explicit model gives Table II (error below 10⁻¹⁵ over 5,000 pairs) and searches for a violation among about 57,000 models in dimensions 2, 4 and 6. None exceeds (36), and optimising the models brings them up to it.

## Not covered

- Infinite-dimensional systems.
- Experiments whose table lacks the symmetry of Table II.
- Sets of more than two states.
