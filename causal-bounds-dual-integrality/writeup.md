# The Dual Integrality conjecture for causal bounds is false

**AI-assisted proof (Claude)**

**Lean status:** complete. Both halves of the conjecture are refuted in Lean, from general definitions of the paper's graphs, queries, valid hyperarcs and dual programs.

**Source.** M. Shridharan and G. Iyengar, *Scalable Computation of Causal Bounds*, ICML 2022 (PMLR 162), Conjecture 4.1; journal version JMLR 24 (2023), paper 22-1081, arXiv 2308.02709, Conjecture 13.

## The conjecture

When some causes are unobserved, the effect of an intervention can often only be bounded, not computed. For a causal graph with context variables V\_A and other variables V\_B, the paper writes the best possible lower and upper bounds as linear programs. Their duals are

- (29) α\_L = max Σ p(v\_B | v\_A) λ(v\_B, v\_A), subject to Σ\_{v\_A} λ(h(v\_A), v\_A) ≤ c^L\_h for every valid hyperarc h,
- (30) α\_U = min Σ p(v\_B | v\_A) λ(v\_B, v\_A), subject to Σ\_{v\_A} λ(h(v\_A), v\_A) ≥ c^U\_h for every valid hyperarc h.

A hyperarc h is a map from values of V\_A to values of V\_B, and it is valid if some choice of response functions produces it. The number c^L\_h is 1 if every such choice satisfies the query and 0 otherwise. The number c^U\_h is 1 if at least one does and 0 otherwise.

**Conjecture (Dual Integrality).** The programs (29) and (30) have optimal solutions with all values in {−1, 0, 1}.

In words: the best bound is always a sum and difference of observed probabilities. The conjecture was based on numerical experiments and on known symbolic bounds, and it motivates the paper's greedy heuristic, which only moves in integer steps.

## Result

**Theorem.** Both halves are false, already for a graph on five binary variables. In the example the exact lower bound is 3/8, while no integer-valued feasible λ gives more than 1/4. For the upper bound the exact value is 5/8, while no integer-valued feasible λ gives less than 3/4.

## The counterexample

Graph: Z₁ → X → Y → W and Z₀ → Y. The context is V\_A = {Z₀, Z₁}, and V\_B = {X, Y, W} share one unobserved confounder.

Query: Q = P(Y(X=0) = 1 | Z₀=1, Z₁=1). (Z₁ is not critical for Q. If every context variable were critical, the paper's closed form would apply.)

For each context (z₀, z₁) the observed (X, Y, W) is uniform on four outcomes, each with probability 1/4:

| z₀z₁ | outcomes xyw |
|---|---|
| 00 | 000, 001, 011, 100 |
| 01 | 000, 100, 101, 111 |
| 10 | 000, 001, 010, 100 |
| 11 | 010, 100, 101, 110 |

### Proof

**The lower bound is at most 3/8.** Take the model that picks one of these eight response types with probability 1/8 each:

| | X | Y | W | reveals Y(Z₀=1, X=0) = 1 |
|---|---|---|---|---|
| 1 | 0 | z₀ | 0 | yes |
| 2 | z₁ | 0 | 1 | no |
| 3 | z₁ | z₀ and x | 0 | no |
| 4 | z₁ | z₀ | not y | yes |
| 5 | z₁ | not z₀ | y | no |
| 6 | z₁ | not z₀ | 1 | no |
| 7 | not z₁ | z₀ and not x | 0 | yes |
| 8 | 1 | 0 | 0 | no |

It produces exactly the table of observed probabilities. A hyperarc has c^L = 1 exactly when some context with z₀ = 1 gives X = 0, Y = 1. That holds for types 1, 4 and 7 only. For the other five types, the listed response function itself has Y(Z₀=1, X=0) = 0. So this primal solution has value 3/8, and by weak duality every feasible λ has value at most 3/8.

**The lower bound is at least 3/8.** Let λ be 1/2 times the following integers, and 0 elsewhere (entries are z₀z₁ : xyw):

- +1 at 00:001, 00:011, 01:000, 10:010, 10:100
- −1 at 10:001, 11:100, 11:111
- −2 at 11:000

There are 2⁸ = 256 choices of response functions, giving 144 valid hyperarcs, and λ satisfies all the constraints (finite check). Its value is ¼ · ½ · (5 − 2) = 3/8, since the entries 00:001, 00:011, 01:000, 10:010, 10:100 (+1 each) and 10:001, 11:100 (−1 each) lie in the table while 11:000 and 11:111 do not.

**No integer solution is optimal.** All observed probabilities are 0 or 1/4, so an integer-valued λ has value in ¼ℤ. This is at most 3/8, so it is at most 1/4. (The value 1/4 is reached by the simple bound P(X=0, Y=1 | Z₀=1, Z₁=1).)

**The upper bound.** Use the same graph and probabilities with the query P(Y(X=0) = 0 | Z₀=1, Z₁=1). Now c^U\_h is 0 exactly on the hyperarcs with c^L = 1 above. The function that is 1 on the context 00, minus λ, is feasible for (30) and has value 5/8, and the same eight types give the matching bound. An integer-valued solution has value in ¼ℤ and at least 5/8, so at least 3/4. ∎

## Remarks

- The refutation excludes all integer-valued solutions, not only those with values in {−1, 0, 1}.
- The example does not need extreme precision: the integer bound is off by a third of the true value (1/4 against 3/8).
- In random numerical tests we found no failure for the plain instrument graph Z → X → Y with up to four values for Z and X (about 38,000 linear programs), nor for graphs with two context variables and two other binary variables. We have no proof that integrality holds there.
- The conjecture's failure does not affect the paper's theorems, which do not use it.

## Checks

- `check.py` verifies the example in exact arithmetic with the Python standard library.
- `lean/DualIntegrality.lean` (Lean 4.36.0, Mathlib v4.36.0) defines the paper's graphs, queries, valid hyperarcs, c^L, c^U and both dual programs in general, states the two halves as `ConjectureL` and `ConjectureU`, and proves `not_conjectureL` and `not_conjectureU`. Nothing is assumed, and only the standard axioms are used.

## Earlier work

We searched GitHub (repositories, issues and code), indexes of AI-written preprints and results, DataCite, OpenAlex and arXiv, and read the papers citing the arXiv version (arXiv 2308.03572, 2601.11242, 2601.17160, 2605.06993 and 2610.25246, and "Causal Bounds in Quasi-Markovian Graphs", 2023), and found no earlier answer (29 December 2026). A 2026 research digest of the paper lists Conjecture 13 as unproved. The conjecture is still stated in the journal version. We could not open M. Shridharan's PhD thesis, *Scalable Optimization Methods for Causal Inference and Discovery* (Columbia University, 2025, doi 10.7916/qxj8-j863), which covers the same topic and may say more about it.
