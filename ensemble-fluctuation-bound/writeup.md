# The lower bound on fluctuations fails for ensembles of tight-coupling refrigerators and engines

**AI-assisted proof (Claude)**

## The question

M. Gerry, N. Kalantar and D. Segal, *Bounds on fluctuations for ensembles of quantum thermal machines*, J. Phys. A 55 (2022) 104005, [arXiv:2109.03526](https://arxiv.org/abs/2109.03526).

Take N independent steady-state machines that work between the same baths but have different energy gaps and couplings. Add up their output currents and their input currents. Let η_N be the ratio of the total mean output to the total mean input, and η_N^(2) the ratio of the total output noise to the total input noise. The paper asks whether

η_N² ≤ η_N^(2)

for machines with tight coupling, where each machine alone gives equality. It proves this in limiting cases. For refrigerators in general it says that the bound "is demonstrated by numerical simulations" (abstract), and Appendix B says: "we hypothesize that the three-level system acting as either a refrigerator or an engine satisfies the lower bound". For thermoelectric engines the paper itself shows violations.

## Result

The bound is false in all three open cases: three-level refrigerators, three-level engines, and thermoelectric refrigerators. It fails already for pairs, and at every operating point:

- **Three-level machines.** Take any three-level refrigerator, with any temperatures, gaps and couplings. Weaken only its coupling to the cold bath and make its cold gap slightly smaller. The new machine is also a refrigerator, and the two together violate the bound. The same holds for engines, with a slightly larger cold gap. The total gap is the same for both machines, as in the paper.
- **Thermoelectric refrigerators.** Take any resonant-level junction that refrigerates, with any temperatures, chemical potentials and couplings. There are other couplings such that every junction with these couplings and a slightly lower level also refrigerates and violates the bound together with the first one.

The violations are small. With the paper's own thermoelectric settings, about 0.23 percent of random pairs violate the bound, by at most 0.2 percent, which is hard to see in a scatter plot. With the paper's three-level settings, which are close to equilibrium, they are far smaller still (relative size at most about 2 × 10⁻⁸ in our search). Further from equilibrium we found up to about 3 percent. So the bound can remain a good approximation, but it is not a law.

This is a statement about the standard models of these machines, not a new experimental fact.

## Why it fails

For machine k let J_k > 0 be the mean number of cycles per unit time, S_k its noise, and a_k, b_k the output and input per cycle, so η_k = a_k/b_k. Put

p = b₂J₂/(b₁J₁ + b₂J₂), λ = b₂²S₂/(b₁²S₁ + b₂²S₂), h = η₂ − η₁.

Then η_N = η₁ + p h and η_N^(2) = η₁² + λ(2η₁h + h²), so

(1)  η_N² − η_N^(2) = h [ 2η₁(p − λ) + h(p² − λ) ].

If b₁ = b₂, then p < λ says exactly that S₂/J₂ > S₁/J₁: machine 2 is noisier per unit of current. By continuity this stays so for nearby gaps. If machine 2 is also slightly less efficient, h is small and negative, the bracket is negative, and (1) is positive. The bound is violated.

So the bound could only hold if, at equal efficiency, all machines had the same noise per unit of current. They do not, because this quantity depends on the couplings and the efficiency does not.

**Thermoelectric junction.** Here S/J = [f_L(1−f_R) + f_R(1−f_L)]/(f_L−f_R) − (T₂/T₁)(f_L−f_R), with T₂/T₁ = 2Γ_LΓ_R/(Γ_L+Γ_R)². Making the couplings more unequal lowers T₂/T₁ and raises S/J.

**Three-level machine.** Let p₀, p₁, p₂ be the rates along the cooling cycle and m₀, m₁, m₂ those against it, P = p₀p₁p₂ and M = m₀m₁m₂. Then

J = (P − M)/c₁, S = (P + M − 2c₂J²)/c₁, S/|J| = (P + M)/|P − M| − 2c₂|P − M|/c₁²,

where c₂ is the sum of all six rates and c₁ = p₀p₁ + p₁p₂ + p₂p₀ + m₀m₁ + m₁m₂ + m₂m₀ + m₂p₁ + m₀p₂ + m₁p₀. Multiply the cold-bath coupling by s. The first term does not change, and the second tends to 0 as s → 0. So for small s the machine is noisier per unit of current. The noise S is positive because c₁² > 2c₂P and c₁² > 2c₂M. ∎

## Lean

`EnsembleBound.lean` (Lean 4.36.0, Mathlib v4.36.0) has no `sorry` and uses only the standard axioms.

- `eventually_violates`: the mechanism above.
- `refrigerator`, `engine`: the three-level results, with Bose–Einstein occupations and Ohmic rates as in the paper.
- `thermoelectric`: the thermoelectric result, starting from the current and noise in the paper's Eq. (31).
- `counting`: derives the three-level J and S from the master equation. If a twice continuously differentiable eigenvalue of the counting generator vanishes at zero field, its first two derivatives at zero are the stated mean and noise, for the heat from any of the baths.

Taken from the physics and not derived in Lean: the master equation, the paper's Eq. (31), and the standard fact that the leading eigenvalue is smooth and generates the cumulants.

## What is not covered

- If all machines have the **same couplings** and differ only in their gaps, we found no violation in 2 million random pairs at each of five sets of temperatures. That version stays open.
- The paper's proofs in the limits of small gap (same couplings) and equal gaps are not contradicted. Its proof at the edge of the cooling window drops a term of second order in the current. Our theorem keeps it, and shows that very close pairs still violate the exact bound there.
- Higher cumulants (n > 2) are not treated.

## Checks

`check.py` compares the three-level formulas with derivatives of the numerically computed leading eigenvalue, gives explicit violating pairs in all three cases at 40 digits, and samples random pairs of thermoelectric and three-level refrigerators.

## Earlier claims

None found on the web, arXiv, GitHub and DataCite (including Zenodo) on 27 December 2026. One author's PhD thesis (Toronto) could not be opened from here, so it was not checked.
