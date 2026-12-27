# The n-site approximation is exact for the one-dimensional majority-vote model

**AI-assisted proof (Claude)**

## The question

P. F. C. Tilles and J. F. Fontanari, *Mean-field analysis of the majority-vote model broken-ergodicity steady state*, arXiv:1203.0162, J. Stat. Mech. (2012).

Agents on a ring hold opinion 0 or 1. At the start each agent independently holds opinion 1 with probability ρ₀. An agent changes its opinion exactly when both neighbours disagree with it. The dynamics stops in one of very many frozen states.

The authors solve the 3-site and 4-site mean-field approximations. They conjecture that the 3-site values for up to three neighbouring agents are exact:

- ρ̄ = ρ₀²(3 − 2ρ₀) (Eq. 24)
- φ̄ = ρ̄ − ȳ for two neighbouring 1s (Eq. 34)
- ψ̄ = ρ̄ − 2ȳ for three neighbouring 1s (Eq. 35)

Here ȳ = ρ₀(1−ρ₀) cosh(2√(ρ₀(1−ρ₀))) − ½√(ρ₀(1−ρ₀)) sinh(2√(ρ₀(1−ρ₀))) (Eq. 30).

From numerical work they also report that "the n-site approximation seems to yield the exact results for steady-state expectations involving n contiguous sites for n > 2", and hope for "further research to prove (or disprove) this assertion".

## The result

**Both statements are true.** For 0 < ρ₀ < 1 and every n ≥ 3, the n-site approximation gives the exact probabilities of all strings of n neighbouring agents on an infinitely long ring. This holds in the steady state and also at every earlier time, once the paper's time scale (1/3 for n = 3, 1/4 for n = 4) is taken out. The three formulas are exact.

"Exact" refers to the limit of a long ring, as in the paper. The formula for the density of 1s, in the form ρ(t) = ρ₀ + ρ₀(1−ρ₀)(2ρ₀−1)(1−e^(−t)), is proved with no limit, for every ring of at least 5 agents.

The main idea, that an unchanged pair separates its two sides, is a known tool for adsorption models ("shielding"). The evenly balanced start (ρ₀ = 1/2) was already partly solved in 2002. Details are under "Earlier work".

## Why it is true

1. If two neighbours disagree now, neither of them has ever changed. An agent changes only when it disagrees with both neighbours, and afterwards it agrees with both. An agent that agrees with a neighbour never changes again, and neither does that neighbour. So a disagreeing pair was there from the start.
2. Such a pair separates the ring. What happens on its left depends only on the left, and what happens on its right only on the right. So, given the pair, the two sides are independent on an infinite ring.
3. The equations for strings of n agents need longer strings only when an end agent is about to change. That agent and its neighbours alternate, so the longer string contains a disagreeing pair among its n − 1 middle agents as soon as n − 1 ≥ 2. By step 2 the factorisation used by the n-site approximation is then an identity. For n = 2 the middle is a single agent and the argument fails, in line with the paper's finding that the pair approximation is not exact.
4. The formulas come from the alternating strings, whose probabilities obey a closed chain of linear equations.

## What Lean checks

`MajorityVote.lean` (Lean 4.36.0, Mathlib v4.36.0) contains no `sorry` and uses only the standard axioms. The main theorem `nsite_exact` covers everything stated above:

- the master equation on a finite ring, with existence, uniqueness and positivity of its solution (`sol_sol`, `Sol.unique`, `Sol.nonneg`);
- convergence of all string probabilities as the ring grows, and as time goes to infinity, with the limits taken in the physical order (first time, then ring size);
- the separation property (`pinf_shield`);
- existence and uniqueness of the solution of the n-site equations for every n ≥ 3 (`pinf_nsite`, `NSite.exact`);
- Eqs. (24), (34) and (35) (`steady_formulas`), and the density on finite rings (`density_exact`);
- that for n = 3 the equations used are Eq. (20) of the paper up to its time scale (`paper_eq20`).

Two modelling points. The n-site equations are written with the paper's factorisation applied to the one neighbour that each end agent needs. The match with the paper's own equations is checked in Lean for n = 3 only; for n ≥ 4 the equations follow the pattern of the paper's Eq. (18), and of Eq. (42), which writes the decomposition out for four sites. String probabilities are taken at a fixed place on the ring, and all places are equivalent by symmetry.

## What stays open

- The n-site approximation is not exact for strings longer than n. The paper shows this for n = 3, and nothing more is claimed here.
- No error bound for finite rings is stated in the main theorem.

## Numerical check

`check.py` (output in `check-output.txt`) compares the n-site equations for n = 3, 4, 5 with the full master equation on a ring of 16 agents (largest difference 8·10⁻¹²) and with simulations of 2,000,000 agents (largest difference 9·10⁻⁴, about the size of the sampling noise).

## Earlier work

- G. De Smedt, C. Godrèche and J. M. Luck, cond-mat/0202465 (Eur. Phys. J. B, 2002), solve the same dynamics as a zero-temperature Ising chain with constrained Glauber dynamics, for initial states symmetric between the two opinions. This already gives the density of disagreeing pairs at ρ₀ = 1/2, which agrees with the formula here. See also Krapivsky and Luck, arXiv:2211.12815.
- Separation by an unchanged block ("shielding") is a well-known tool for random sequential adsorption; see J. W. Evans, Rev. Mod. Phys. 65, 1281 (1993). The idea of the proof is therefore not new. We found no earlier application of it to this question.
- Searches of the web, arXiv, GitHub and DataCite found no earlier proof or claim for ρ₀ ≠ 1/2 or for general n. The list of papers citing 1203.0162 could not be opened, so a proof in one of those could have been missed.

This is a mathematical statement about a model from statistical physics.
