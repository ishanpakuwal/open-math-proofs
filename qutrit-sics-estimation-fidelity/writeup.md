# Three-copy estimation distinguishes all inequivalent qutrit SICs

**AI-assisted proof (Claude)**

## The question

A SIC in dimension 3 is a measurement on a three-level quantum system (a qutrit) with nine outcomes, given by nine pure states that all overlap equally. Up to a change of basis and relabelling the outcomes, these measurements form a one-parameter family, with a parameter φ between 0 and π/9. It had been unclear whether the different members behave differently in any task.

H. Zhu, "Quantum Measurements in the Light of Quantum State Estimation", PRX Quantum 3, 030306 (2022), arXiv:2111.02841, looked at this task: given three copies of an unknown random pure state, measure each copy with the same SIC and guess the state. The average quality of the best guess is the three-copy estimation fidelity F(φ). A numerical plot suggested that F increases with φ on [0, π/9], and the paper states:

> Conjecture 1. Two SICs in dimension 3 can achieve the same three-copy estimation fidelity iff they are unitarily equivalent.

The paper calls the formula for F "too complicated to be informative" and says that "a simple explanation is yet to be found".

## Result

**The conjecture is true.** There is also a simple formula. For 0 ≤ φ ≤ π/9,

  9720 · F(φ) = C + 135 [cos(φ − π/3) + 2 cos(π/9) cos φ] + 54 [cos(2φ − 2π/3) + 2 cos(2π/9) cos 2φ],

where C ≈ 5552.073 does not depend on φ. Both brackets are strictly increasing on [0, π/9], so F is too. It rises from about 0.60998 to about 0.61385.

This is a mathematical statement about quantum measurements. It is not a new claim about nature, although it does say that an ideal experiment could tell any two inequivalent qutrit SICs apart in this way.

## Proof

**The fidelity.** By equations (37) and (44) of the paper, F is the sum of ‖Q(A⊗B⊗C)‖/360 over all ordered triples of outcomes, where Q is an explicit symmetric expression in A, B, C and the norm is the operator norm. Each outcome is one third of a projector, so each triple contributes ‖Q‖/27 with Q evaluated on the projectors.

**Three blocks.** Let ω = e^{2πi/3}. The nine vectors split into three blocks of three. The vectors of block j have entry 1 in place j+1, entry −e^{iφ}ω^k in place j+2 (k = 0, 1, 2), and 0 in place j, up to normalisation and an overall phase.

**Triples from at most two blocks do not depend on φ.** A diagonal unitary can remove the factor e^{iφ} from two blocks at once. It turns the triple at φ into the triple at 0, and conjugating by a unitary does not change the norm of Q.

**Triples with one vector from each block.** There are 6 · 27 = 162 of them. A diagonal unitary makes the three relative phases equal to a common value e^{iτ}, where e^{3iτ} is the product of the three phases, namely −e^{3iφ}ω^{k₁+k₂+k₃}. The three vectors are then cyclic shifts of each other, so Q is a circulant matrix and the Fourier basis diagonalises it. Its eigenvalues are g(cos τ), g(cos(τ + 2π/3)) and g(cos(τ − 2π/3)), where

  g(h) = 5/2 + h + 2h² + 2h³.

The function g is increasing and positive on [−1, 1]. We may choose |τ| ≤ π/3, and then cos τ is the largest of the three cosines, so ‖Q‖ = g(cos τ). For 0 ≤ φ ≤ π/9 the values of τ are φ − π/3, φ − π/9 and φ + π/9, and each occurs 54 times.

**The formula.** By the multiple-angle formulas, g(cos τ) = 7/2 + (5/2) cos τ + cos 2τ + ½ cos 3τ. In the sum over the three values of τ, the cos 3τ terms cancel:

  cos(3φ − π) + cos(3φ − π/3) + cos(3φ + π/3) = −cos 3φ + cos 3φ = 0.

What is left is the formula above.

**Monotonicity.** Both brackets have the form B(x) = cos(x − 3a) + 2 cos a cos x, with a = π/9, x = φ in the first and a = 2π/9, x = 2φ in the second. For 0 ≤ x < a,

  B′(x) = sin(3a − x) − 2 cos a sin x = sin(a − x) (1 + 2 cos 2a) > 0,

because 2a ≤ 4π/9 < 2π/3. So F is strictly increasing on [0, π/9].

**Conclusion.** F does not change under a change of basis or relabelling, so equivalent SICs have equal fidelity. For the converse, every SIC in dimension 3 is unitarily equivalent to a member of the family (Hughston and Salamon, "Surveying points in the complex projective plane", arXiv:1410.5862, Theorem 5.5; see also Szöllősi, arXiv:1402.6429). Every member is equivalent to one with φ in [0, π/9]: shifting φ by 2π/9 amounts to a diagonal unitary and a relabelling, and changing the sign of φ amounts to swapping two basis vectors. Two SICs with equal fidelity therefore have the same φ in [0, π/9], and so they are equivalent. ∎

## What Lean checks

`QutritSIC.lean` (Lean 4.36.0, Mathlib 4.36.0) has no `sorry` and uses only the standard axioms.

- `conjecture_family`: the conjecture for all members of the one-parameter family, with nothing assumed.
- `conjecture`: the conjecture for all SICs in dimension 3. It takes one published theorem as a hypothesis, the classification of Hughston and Salamon quoted above. **That classification is not proved in Lean.**
- `fidelity_sic` with `G_eq`: the formula for F, with the constant left as a finite sum.
- `fidelity_strictMono`: F is strictly increasing on [0, π/9].
- `sic_inequivalent`: different φ in [0, π/9] give inequivalent SICs.
- `sic_isSIC`: every member of the family is a SIC.

In Lean, the fidelity is defined by equations (37) and (44) of the paper. That these equations give the best average guess is taken from the paper.

## Numerical check

`check.py` computes F from the definition with the symmetric projector (equations 33 and 36), not from the simplified expression. It agrees with the formula to 12 decimals at 13 values of φ.

## Earlier work

We found no earlier proof on arXiv, Zenodo or GitHub (searched on 26 December 2026). An open GitHub issue in the-omega-institute/trureturing, dated 25 October 2026, lists this conjecture as a problem to attempt. Its full text could not be opened from here, and no pull request naming the paper was found.

## Not covered

- SICs in other dimensions.
- Collective measurements on the three copies.
