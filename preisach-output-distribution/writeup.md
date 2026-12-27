# The output distribution of the symmetric Preisach hysteresis model

**AI-assisted proof (Claude)**

## The question

S. Schubert and G. Radons, *Preisach models of hysteresis driven by Markovian input processes*, Phys. Rev. E 96, 022117 (2017), arXiv:1706.05182, Section III C.

The Preisach model describes hysteresis, for example in magnets, as a superposition of many two-state switches. A symmetric switch with threshold α > 0 jumps to +1 when the input is at least α, to −1 when the input is at most −α, and otherwise keeps its state. The output is y = ∫ s_α μ(α) dα, where μ is the Preisach density.

Drive the model with independent, identically distributed, symmetric inputs X. Put u(α) = P(|X| > α). Schubert and Radons show that only the *effective Preisach density* μ̃(u), the density μ expressed in the variable u, matters. For heavy-tailed inputs and densities they get μ̃(u) = γ u^(γ−1), their Eq. (10). From simulations they propose that the stationary output then has the density

  p(y) = Γ(a+1/2) / (Γ(a) √π) · (1 − y²)^(a−1) on [−1, 1], with a = 1/(2γ),  (22)

and write: "Unfortunately, we are currently not able to prove Eq. (22)".

## The result

**Theorem.** Eq. (22) is correct for every γ > 0. Precisely: let the inputs be independent with one common law that is symmetric and has no atoms. Let the switches with threshold above α carry total weight u(α)^γ for every α ≥ 0. Start the switches in any (measurable) states between −1 and 1. Then for every continuous function f,

  E f(y_t) → ∫ f(y) p(y) dy as t → ∞.

So the output converges in distribution to (22), and the limit doesn't depend on the initial state. In other words, the fraction (1+y)/2 of weight in the up state has the Beta(a, a) distribution.

This is a mathematical statement about a standard model in physics. It turns an empirical formula into a theorem. It isn't a new prediction about a particular material.

## The idea

Look backwards from time t. The switches with threshold below |X_t| all have the sign ε of X_t. The others were not touched at time t, so they form a copy of the same model restricted to larger thresholds. The variable u(|X_t|) = U is uniform on [0, 1], so the untouched switches have weight V = U^γ. By the scaling of the power law, the restricted model looks like the full one after dividing by V. In the stationary state

  Y = (1 − V) ε + V Y′ in distribution, with Y′ a copy of Y, and V, ε, Y′ independent.  (∗)

Here V has the Beta(1/γ, 1) distribution. Repeating (∗) breaks a stick of length one into random pieces, each with an independent random sign. This is Sethuraman's construction of the Dirichlet process with parameter θ = 1/γ, and the total length of the pieces with sign + is Beta(θ/2, θ/2). That is (22).

## The proof (as checked in Lean)

The Lean proof avoids Dirichlet processes and works with moments.

1. *Recursion.* Let Z_t(β) be the output of the switches with threshold above β, and T(β) = u(β)^γ their weight. If |X_t| ≤ β then Z_{t+1}(β) = Z_t(β). Otherwise Z_{t+1}(β) = sgn(X_t)(T(β) − T(|X_t|)) + Z_t(|X_t|). The input X_t is independent of the past and symmetric. So the moments E_t^n(β) = E[Z_t(β)^n] satisfy

  E_{t+1}^n(β) = (1 − u(β)) E_t^n(β) + ∫_{|x|>β} Σ_{k even} C(n,k) (T(β) − T(|x|))^k E_t^{n−k}(|x|) dρ(x).

2. *Fixed point.* E^n(β) = p_n T(β)^n solves this, where p_0 = 1, p_1 = 0 and p_{n+2} = (n+1)γ/((n+1)γ+1) · p_n. This uses that u(|X|) is uniform, together with the integrals e(m,k) = ∫₀¹ u^{γm}(1 − u^γ)^k du. The identity Σ_{k even} C(n,k) p_{n−k} e(n−k,k) = p_n follows by induction from one-step relations between these integrals.

3. *Convergence.* By induction on n, for every ε there is a time after which |E_t^n(β) − p_n T(β)^n| ≤ ε T(β)^{n/2} for all β ≥ 0 at once. The weight T^{n/2} is what makes this work: switches with huge thresholds are almost never reached and converge arbitrarily slowly, but they carry little weight.

4. *Identification.* The numbers p_n are the moments of the density (22), by integration by parts and the Beta integral. All outputs lie in [−1, 1], so convergence of moments gives convergence of E f(y_t) for every continuous f, by Weierstrass approximation.

## What Lean covers

`PreisachOutput.lean` (Lean 4.36.0, Mathlib v4.36.0) contains the whole theorem, with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound).

- `Preisach.upd`, `state`, `output` define the switches, their states and the output. `dens` is the density (22). `tail ρ β` is P(|X| > β).
- `Preisach.main` is the theorem above.
- `Preisach.exists_preisach_measure` shows that a Preisach measure with the required weights exists for every such input law and every γ > 0.

In Lean, Eq. (10) is stated in integrated form: the thresholds above β have weight u(β)^γ. This is equivalent to μ̃(u) = γ u^(γ−1), because ∫₀^{u(β)} γ v^(γ−1) dv = u(β)^γ. The inputs are assumed to have no atoms, which includes every input with a density.

## Remark, by hand only

If the input is positive with probability p, independently of its size, the same picture gives (1+y)/2 the Beta(p/γ, (1−p)/γ) distribution. This isn't in the Lean file. Simulations agree with it.

## Not covered

- Inputs with memory (the paper's Section IV) and Preisach models with general, non-symmetric switches.
- A rate of convergence. For small γ it is slow, because the initial state survives in the switches with the largest thresholds.

## Numerical checks

`check.py` does the following; the output is in `check_output.txt`.

- It compares the first 20 moments with those of (22) in exact arithmetic. They are equal.
- It simulates the model by looking back from a very late time, including the two cases γ = 1/5 and 6/5 shown in the paper. The results agree with (22), and a deliberately wrong exponent is rejected.
- It simulates 400 discrete switches directly from the definition, for 1000 steps. For γ = 1.2 and 2 this does *not* match (22) in a Kolmogorov–Smirnov test. The reason is the discretisation: for γ > 1/2 the density is unbounded at ±1, and a finite set of switches collects the mass nearest ±1 exactly at ±1. The share found there matches the predicted mass near −1 for γ = 1.2 and 2.
- With a continuum of switches and the same inputs, most of the gap disappears. What remains depends on the length of the history: it is clear after 30 steps and small after 1000. For 10^6 steps or more it is below 0.003 with 400,000 samples.

## Earlier work

No earlier proof was found (arXiv, GitHub including AI projects' issues and pull requests, DataCite and Zenodo including deleted records, web search, 27 December 2026). S. Schubert's doctoral thesis on the same subject was searched in its first 100,000 of about 120,000 characters. It also treats the formula as an empirical fit. The link between random stick-breaking and Beta distributions is classical (Sethuraman 1994).
