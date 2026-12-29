# Where should a random search restart?

**AI-assisted proof (Claude)**

## The question

A searcher diffuses on a line (diffusion constant D) and, at rate r, is sent back to a restart point drawn from a distribution μ. The target sits at an unknown place with density P_T. Which μ makes the mean search time shortest?

Evans and Majumdar, *Diffusion with optimal resetting*, J. Phys. A 44 (2011) 435001, [arXiv:1107.4225](https://arxiv.org/abs/1107.4225), found the answer when nothing forces μ to be nonnegative (their Eq. (56)). That formula can become negative, and then it is not a distribution. Their conclusion says that finding the optimum is then "an open problem", that "one might expect" it to vanish "for some regions of x", and: "However, we have no proof that this is the case."

## Earlier claim

The core of this problem was **claimed earlier by Zixuan He**, "Optimal physical resetting distributions for arbitrary target laws", Zenodo [10.5281/zenodo.24701576](https://doi.org/10.5281/zenodo.24701576), 1 December 2026. Zenodo has since removed the record, but the paper is still in the author's [GitHub archive](https://github.com/eli3360593302-hue/published-preprints). We found it only after our proof was finished. We read its main text and its proof of the optimality condition and saw no gap there, but did not check every proof. It covers:

- existence and uniqueness of the optimum, and the condition that characterises it, for **arbitrary** target laws, which is more general than our version;
- the exact optimum for a Gaussian target: the same switch, the same equation for the cut-off, and the same point masses at the two ends as below;
- a smooth target whose optimum has unbounded support, so "leaves an interval empty" cannot be strengthened to "has compact support" for all targets.

The argument for the optimality condition is also essentially the same. So those parts are not new here. What we did not find there or elsewhere:

- the exact optimum for **every** smooth, symmetric, log-concave target, not only the Gaussian (but see the next paragraph);
- the general statement that an interval is left empty whenever Eq. (56) goes negative;
- the global optimality of the centre for narrow exponential targets;
- a Lean proof of any of it.

The exact optimum for smooth strictly log-concave targets, including asymmetric ones, was also posted earlier in [blakestone-x/math](https://github.com/blakestone-x/math/tree/main/Probability/Evans-Majumdar-Stochastic-Resetting-Logconcave-Optimal-Location-20261225) (25 December 2026, two days before this result was published), without Lean. It also credits He. Our symmetric case is contained in it, so that part is not new here either.

## Results

Write a = √(r/D). Everything below is proved in Lean.

1. **The authors' expectation is right.** Let P_T be positive and √P_T twice continuously differentiable. If Eq. (56) is negative at one point, the optimal distribution gives zero probability to some open interval (`paper_question`).
2. **There is exactly one best distribution** whenever some distribution has a finite mean search time (`exists_optimal`, `IsOptimal.unique`).
3. **Exact solution for bell-shaped targets.** Let P_T ∝ e^(−2V) with V even, twice continuously differentiable, V″ ≥ 0. Let F(y) = a ∫ over x > y of e^(2(V(y) − V(x)) + a(x − y)) dx.
   - If V′ ≤ a everywhere and V is not constant: Eq. (56) is a genuine distribution and is optimal (`formula_optimal`).
   - If V′ exceeds a somewhere and F(0) ≤ 1: always restart at the centre (`single_point_optimal`).
   - If V′ exceeds a somewhere and F(0) > 1: use Eq. (56) on an interval [−y, y], where F(y) = 1, **plus equal point masses at −y and y** (`interval_optimal`). Every optimum has these two point masses (`optimum_has_atoms`), so no distribution given by a density alone is optimal.
4. **Gaussian target** (`gaussian_optimum`). The paper builds a compactly supported candidate, cut off at a/(2β). In the regime F(0) > 1 the true cut-off is strictly smaller and has point masses at the ends. The paper offers compact support as a possibility and does not claim that its candidate is optimal.
5. **Exponential target** (`exponential_narrow`, `exponential_broad`). The paper's two regimes are optimal among all distributions. The paper states local optimality of the narrow regime and omits the proof.

## Why it is true

The mean search time depends on μ through ∫ P_T/p\*, where p\* is linear in μ, so the problem is convex. Moving a little restart probability to a point y changes the time at a rate given by φ(y) = ∫ P_T(x)/p\*(x)² K(x − y) dx, with K(x) = (a/2)e^(−a|x|). A distribution is optimal exactly when φ never exceeds the current value, and then φ equals that value wherever μ puts mass.

- *Empty interval.* If μ charged every interval, φ would be constant on the whole line. A second difference of K is a positive bump of small width, so a constant φ forces P_T/p\*² to be constant. Then p\* ∝ √P_T, which is Eq. (56), and that is not a distribution.
- *Point masses.* On [−y, y] the same argument gives Eq. (56). Outside, p\* decays exponentially. The condition F(y) = 1 is what keeps φ flat inside, and P_T/p\*² crosses its average only once outside, so φ is smaller there. F(y) = 1 happens before the density has vanished smoothly, and the missing slope of p\* is supplied by point masses.

## What Lean covers

`OptimalResetting.lean` (Lean 4.36.0, Mathlib v4.36.0) proves all the results above, using only the standard axioms. The starting point is the paper's Eq. (49) for the mean search time. The file also derives that equation for a fixed target from the backward equation D u″ − r u + r⟨u⟩ = −1 (`mean_time_formula`). It does not derive the backward equation from Brownian motion.

## Numerical check

`check.py` minimises the mean search time on a grid by an iteration that does not use the predicted answer, for five Gaussian targets and one quartic target. The minimum agrees with the prediction to within about 4 parts in 10,000. The grid value can fall slightly below the exact one because of the discretisation. See `check-output.txt`.

## What this says

It is a statement about a standard mathematical model of search, not a measurement of a real system. Targets with several peaks, higher dimensions, and restart rates that vary in space are not covered by the exact solution.

## Files

- `OptimalResetting.lean`: the full proof
- `check.py`, `check-output.txt`: numerical check
