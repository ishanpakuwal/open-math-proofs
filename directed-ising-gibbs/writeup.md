# Directed Ising models: no Gibbs stationary state above two dimensions

**AI-assisted proof (Claude)**

## The question

C. Godrèche and A. J. Bray, *Nonequilibrium stationary states and phase transitions in directed Ising models*, J. Stat. Mech. (2009) P12016, arXiv:0911.4011.

In a directed Ising model each spin feels only half of its nearest neighbours: one from each pair of opposite neighbours. The paper asks for flip rates for which the usual Boltzmann–Gibbs measure of the Ising model is still stationary. It finds such rates, unique up to a time scale, for the chain, the square lattice and the triangular lattice, and none for the cubic lattice. For coordination number z ≥ 8 it states that rates of exponential form fail, and then says:

> We conjecture that this property extends to any form of the rates.

It concludes that directed models with Gibbsian stationary states exist only in dimensions one and two. Section 6 says that a completion of the proof for z ≥ 8 "would be desirable".

## The result

The conjecture is true. More exactly, let Λ be a lattice in a Euclidean space of any dimension, and let V be any choice of half of its nearest neighbour vectors, one from each pair ±v. Put the model on the periodic lattice Λ/nΛ with n ≥ 5, with coupling K ≠ 0 of either sign. Each spin flips with a rate w that is an arbitrary function of the spin and of the spins in the directions V, the same function at every site.

**Theorem.** Nonzero rates that leave the Gibbs measure stationary exist if and only if |V| ≤ 2, or V = {a, b, a + b}. In these cases strictly positive rates exist.

Consequences:

- For z ≥ 8 the only solution is w = 0. This is the conjecture.
- The same holds whenever V spans three or more dimensions, whatever z is. This includes the cubic lattice.
- On the triangular lattice the choice of half matters. Three consecutive neighbours (the case in the paper) work. Three neighbours at 120 degrees do not.

The statement does not even use that rates are positive. It is a mathematical theorem about a model used in physics, not a statement about a measured system.

## Idea of the proof

Write s_i for the spins and E(s,t) = exp(−2K s t). Dividing the stationarity condition by the Gibbs weight gives, for every configuration,

  Σ_i [ a(s_i, s_{i+V}) Π_v E(s_i, s_{i−v}) − w(s_i, s_{i+V}) ] = 0,  with a(s,τ) = w(−s,τ) Π_v E(s,τ_v).

The tool is the difference operator D_x: the value of a function minus its value after flipping the spin at x. It kills every term that does not involve the spin at x. Applying it at a few well-chosen sites leaves only one or two terms of the sum.

1. **The rates must be exponential.** Apply D at b and at −b, for b in V. By the parallelogram law, no site other than 0 is within one step of both. So only the term i = 0 survives, and it says that a(s,τ) does not depend on τ_b. This holds for every b, so w(s,τ) = p(−s) Π_v E(s,τ_v). The configuration with all spins up gives p(1) = p(−1) = α. This step holds on every lattice, and it is the step the paper left open: once the rates are known to be exponential, only the exponential case is left.
2. **Exponential rates fail.** Now α Σ_i (Π_v E(s_i,s_{i−v}) − Π_v E(s_i,s_{i+v})) = 0.
   - Suppose that for every site c ≠ 0 some −v (v in V) is not within one step of c. Apply D at all sites −v. Only one term survives and it is not zero, so α = 0.
   - Otherwise there is a vector g ≠ 0 such that every v in V is g or satisfies 2 v·g = |g|². Take three vectors of V other than g. They exist unless V = {g, a, g − a}, which is the excluded case. Apply D at 0 and at minus these three vectors, and compare the components along g. The only surviving terms are the incoming one at 0 and, if g is in V, the outgoing one at −g. At the all-up configuration, with q = exp(−2K) and m = |V|, they add up to (q − 1/q)³ (q^(m−3) + q^(3−m)) if g is not in V, and to (q − 1/q)³ (q^(3−m) + q^(m−5)) if g is in V. Neither is zero, so α = 0.
3. **The converse** is the calculation in the paper: for |V| ≤ 2 or V = {a, b, a + b} the two sums agree term by term after translations.

## What Lean checks

`DirectedIsing.lean` (Lean 4.36.0, Mathlib v4.36.0) contains the whole argument. It has no `sorry`, uses only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and assumes no result from the literature.

- `gibbs`, `Stationary`: the Boltzmann weight and the stationary master equation.
- `Half`: a choice of half of the nearest neighbour vectors, scaled to length 1.
- `conjecture`: the case z ≥ 8.
- `three_dimensions`: the case where V spans at least three dimensions.
- `classification`: the "if and only if" above, for positive rates and for nonzero real rates.
- `no_directed_gibbs`: the general form, for any finite periodic version of the lattice in which no nonzero vector of length at most 4 is a period.
- `finite_torus`: Λ/nΛ is finite, so the theorems are not empty.

## What is not covered

- Rates that differ from site to site, or that depend on other spins.
- Subsets of neighbours that are not one from each opposite pair.
- Structures with more than one site per cell, such as the honeycomb lattice. Godrèche settled that case in 2013 ([arXiv:1302.5279](https://arxiv.org/abs/1302.5279), Section 4.5), for rates that are the same in every cell and unchanged when all spins are reversed: there, a stationary Gibbs measure forces detailed balance.
- Very small periodic systems (n ≤ 4).

## Numerical check

`null.py` solves the linear balance equations at cosh 2K = 5/3 and prints the dimension of the space of solutions w, for every choice of half. Output in `null-output.txt`: dimension 1 for the chain, the square lattice and the {a, b, a + b} halves of the triangular lattice; 0 for the third kind of triangular half, the cubic lattice, the body-centred cubic lattice, stacked triangular layers (z = 8) and a lattice with z = 10. Larger cases were not run.

## Earlier work

The paper gives the cubic case and the exponential case for z ≥ 8 (the latter as "some more work can convince the reader"). Godrèche, *Rates for irreversible Gibbsian Ising models*, arXiv:1302.5279, returns to the cubic lattice and treats the honeycomb lattice by linear algebra, calls the answer in higher dimensions "presumably negative", and says it "would be desirable to answer the same question by other means" that generalise the z ≥ 8 argument. It also shows that infinite temperature is different, which is why K ≠ 0 is needed here. A search of GitHub, DataCite (Zenodo) and the web on 27 December 2026 found no earlier proof or claim of the conjecture.

## Rerunning

    lake env lean DirectedIsing.lean     # inside a Mathlib v4.36.0 project
    python3 null.py                      # needs numpy, about a minute
