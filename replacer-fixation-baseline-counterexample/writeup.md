# Replacer invaders can beat the regular-graph baseline when r is small

**AI-assisted proof (Claude)**

## Source

Michal Pecho, Jakub Svoboda, Lenka Kopfová, Josef Tkadlec, Krishnendu Chatterjee, *Replacers and their evolutionary stability in the Moran process on graphs*, arXiv 2608.06552 (v1, Aug 2026). Theorem 3 proves, for every connected graph G_N with N ≥ 3 nodes,

    ρ^R_r(G_N) < (1 − 1/r)/(1 − r^{−N})   (1/N at r = 1)

for r = 1 (hence near 1) and for r ≥ 2. The Discussion (p. 9) asks: "Is the same true for arbitrary r? Our numerical results for small N and our simulation results for large N suggest so." (Catalog: 10m-u/open-problems-catalog Q2091, open as of 6 Oct 2026.)

**Model.** This is birth–death updating. Each node holds an invader (fitness r) or a resident (fitness 1). A parent is chosen with probability proportional to fitness. Its offspring replaces a uniformly chosen neighbour of the opposite type; if there is none, nothing happens. ρ^R_r(G) is the probability that a single invader, placed at a uniformly random node, takes over.

## Answer: no, not for small r

**Theorem.** Let P be the triangular prism C_3 □ K_2 (6 nodes, 3-regular). Then

    ρ^R_r(P) > (1 − 1/r)/(1 − r^{−6})

for r = 1/1000, 1/200 and 1/150 (and for r = 10⁻⁶). This is checked in exact rational arithmetic. Moreover,

    lim_{r→0} ρ^R_r(P) / r⁵ = 73/72,

while the baseline is r⁵(1 + O(r)). So the inequality fails for all sufficiently small r > 0. Numerically the crossover is near r ≈ 1/148 (at r = 1/120 the inequality holds again).

A second example: the complement of the 7-cycle (4-regular, 7 nodes) has limit ratio 52123/51840 > 1, and at r = 10⁻⁴ its fixation probability exceeds the baseline exactly (ratio 1.00516).

Larger examples get worse. The limit ratio is 33/32 for the cube C_4 □ K_2, 137669/128000 ≈ 1.0755 for C_5 □ K_2, and ≈ 1.1406 for C_6 □ K_2. Cycles and complete graphs give exactly 1.

## Why: the small-r expansion

Embed the process in its jump chain (wasted steps removed). In a state s with k invaders (0 < k < N), let A(s) be the number of invaders with a resident neighbour and B(s) the number of residents with an invader neighbour. B(s) ≥ 1 because the graph is connected. A step adds the node v next to invader u with probability r/(|opp(u)|·(rA + B)), and removes some invader with total probability B/(rA + B).

*Order of ρ.* Every gain has probability at most rN. Compare the invader count with a birth–death chain whose up-probability is rN/(1 + rN). Standard gambler's-ruin bounds then give x(s) = O(r^{N−|s|}), where x(s) is the fixation probability from s.

*Leading coefficient.* Plug this into x(s) = Σ_gains P·x(s+v) + Σ_losses P·x(s−w). The loss terms are O(r^{N−|s|+1}), and the gain terms give, by downward induction on |s|,

    x(s) = c(s) r^{N−|s|} + O(r^{N−|s|+1}),    c(full) = 1,
    c(s) = (1/B(s)) Σ_{invaders u} Σ_{v ∈ opp(u)} c(s ∪ {v}) / |opp(u)|.

So ρ^R_r(G) = c(G) r^{N−1} + O(r^N) with c(G) = (1/N) Σ_v c({v}). The baseline (1 − 1/r)/(1 − r^{−N}) = r^{N−1}(1 − r)/(1 − r^N) has leading coefficient 1. Any connected graph with c(G) > 1 is therefore a counterexample for small r. lead.py computes c(G) exactly by this recursion. It gives 73/72 for the prism, and exactly 1 for C_N and K_N (K_N: ρ = (1 + 1/r)^{−(N−1)}, from the paper's Theorem 1).

*Intuition (heuristic, not used in the proof).* For small r the invader survives only by winning N − 1 races in a row against the residents next to it. On the prism, the invaders can first fill a triangle, whose remaining residents each touch only one invader. This keeps B(s) small along many of the growth paths. On the path from an endpoint, the paper's extremal case, every race has B = 1 but there is only one route.

## Checks

- certificate.py, with certificate_output.txt: exact Fraction solve of the 2^N-state absorption system. For the prism it gives ρ > baseline at r = 10⁻⁶, 1/1000, 1/200 and 1/150 (ratios 1.01389, 1.01184, 1.00367, 1.00028), and ρ < baseline at r = 1/120. For the C_7 complement at r = 10⁻⁴, the ratio is 1.00516.
- The exact solver reproduces the paper's ρ^R_r(K_4) = (1 + 1/r)^{−3} at r = 1/3.
- fix.py is a floating-point sweep over all connected graphs with 3 to 7 nodes. For r ∈ {0.05, …, 1.9}, every ratio is below 1 (max 0.955, for cycles at r = 0.05), consistent with the paper's Fig. 4. Over all graphs with up to 7 nodes, the only graphs with c(G) > 1 are the prism (N = 6) and two 7-node graphs.

## Relation to the paper's Remark 2

Right after the question, the paper notes that a similar-sounding statement fails for r ≪ 1. On some graphs, replacers fix more often than ordinary (Moran) invaders on the same graph. Supplementary Remark 2 gives the star on 4 vertices for r < 1, which is not regular. That comparison is graph by graph, against ρ^M_r(G). The question here compares against the regular-graph baseline (1 − 1/r)/(1 − r^{−N}), which is what Theorem 3 bounds. For a non-regular graph these two comparisons differ.

The prism is regular, and for regular graphs the ordinary Moran fixation probability equals the baseline (the isothermal theorem). So on the prism the two comparisons coincide, and the prism is also a regular graph on which replacers beat ordinary invaders for small r. This strengthens Remark 2 from a non-regular example to a regular one.

## What stays open

The question for 1 < r < 2, and for r < 1 down to about 1/150 on graphs this small, is untouched. On larger graphs (prisms C_n □ K_2 with growing n) the small-r excess grows, so the threshold below which the inequality can fail may move up with N. Restricting to r ≥ some r_0 (or to 1 < r < 2) is the natural corrected question.

Lean: see "Lean check" at the end. Earlier answers: none found. Searched GitHub (arXiv id, "replacers" "Moran process") and the paper's citing works on 2026-12-26. The catalog listed it as open on 6 Oct 2026.

## Lean check

File: [PrismReplacers.lean](PrismReplacers.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean PrismReplacers.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** the triangular prism counterexample, for the process itself.
  - The process is defined as a Markov chain on the 64 states (sets of invaders): `P r s t` is the one-step probability (parent chosen with probability proportional to fitness, offspring replaces a uniformly chosen neighbour of the opposite type, no change if there is none), and `Pn r n s t` the n-step probability.
  - The fixation probability `fixProb r s` is the probability of absorption in the all-invader state: the limit (equal to the supremum, since that state is absorbing) of the probability of being there at time n.
  - `isFixation_fixProb` derives the first-step equations from this definition: fixation probability 0 with no invaders, 1 with six, and the one-step average otherwise.
  - Hence `rho_formula_process` gives the exact formula for ρ (the average over a uniformly random starting node), `beats_baseline_iff_process` the exact range of r in which the prism beats the baseline, and `counterexample_process` covers all 0 < r ≤ 1/150. The same results stated from the equations alone (`rho_formula`, `beats_baseline_iff`, `counterexample`, and `exists_fixation`, an explicit solution) are kept.
- **Assumed:** Nothing beyond Mathlib.
- **By hand only:** the remarks on the complement of the 7-cycle and on larger prisms.
