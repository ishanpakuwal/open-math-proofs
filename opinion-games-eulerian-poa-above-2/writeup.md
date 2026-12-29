# The price of anarchy bound Δ + 1 for Eulerian opinion games is exact for every Δ (so PoA > 2 occurs)

**AI-assisted proof (Claude)**

**Lean status:** Complete. Lean proves that the price of anarchy of simple Eulerian digraphs with in- and out-degree at most Δ is exactly Δ + 1 for every Δ (upper bound re-proved, with credit to Bindel, Kleinberg and Oren), and checks the 28-vertex example with PoA > 2 in exact arithmetic.

**Source.** D. Bindel, J. Kleinberg, S. Oren, "How bad is forming your own opinion?", FOCS 2011; Games and Economic Behavior 92 (2015) 248–265; arXiv 1203.2973. End of Section 3 (arXiv) / 4.2 (journal):

> "For general Eulerian graphs we leave open the question of whether the bound of Δ + 1 is a tight bound or not. Indeed, it is an intriguing open question whether there exists a Eulerian graph with PoA greater than 2."

The graphs there are unweighted (the Δ+1 proof uses 0/1 weights). Chen, Chen and Lu (Oper. Res. Lett. 2016, arXiv 1602.02527) recover the d+1 upper bound for d-regular Eulerian graphs but do not settle tightness.

**Model.** Player i has internal opinion s\_i and chooses z\_i; cost c\_i(z) = (z\_i − s\_i)² + Σ\_j w\_ij (z\_i − z\_j)², with w\_ij ∈ {0,1} the arcs of a digraph. Social cost C(z) = Σ\_i c\_i(z). The unique Nash equilibrium y solves (I + L)y = s, L = D\_out − W. PoA = sup\_s C(y)/min\_z C(z).

## Results

**Theorem 1 (Δ + 1 is exact, for every Δ).** For every d ≥ 1, the blow-up G\_{n,d} of the directed n-cycle (vertex set Z/n × [d], arcs (i,a) → (i+1,b) for all a, b) is a simple d-regular Eulerian digraph with

PoA(G\_{n,d}) ≥ (d+1)(1 + dδ\_n) / (1 + (d+d²)δ\_n),  δ\_n = 2 − 2cos(2π/n),

which tends to d + 1 = Δ + 1 as n → ∞. Together with BKO's upper bound PoA ≤ Δ + 1 (their Proposition 3.7), the bound is exactly right for every Δ. In particular (d = 2) Eulerian graphs with PoA > 2 exist, which answers both open questions at once.

**Theorem 2 (a small explicit example).** The circulant digraph on Z/28 with arcs i → i+1 and i → i+2 (simple, no loops, in- and out-degree 2) has PoA > 2. Exact certificate: integer opinions s, the equilibrium y, and a profile z with C(y) = 5,737,312 > 2 · 2,783,658 = 2 · C(z) (ratio 2.0611, which is this graph's PoA). The 2-fold blow-up of the directed 16-cycle (32 vertices) also has PoA > 2 (2.045). No connected circulant with at most 26 vertices beats 2 (exact Fourier formula, all connection sets of size ≤ 4); 27 vertices with {19, 23} does.

## Proof of Theorem 1

*Reduction to a weighted cycle.* Take s constant on each cluster, s\_(i,a) = t\_i. The equilibrium is then cluster-constant (it is unique, and the cluster-constant solution of (1+d)y\_i − d y\_{i+1} = t\_i solves (I+L)y = s). C is convex and invariant under permuting vertices inside a cluster (these permutations fix s), so averaging an optimum over them gives a cluster-constant optimum. On cluster-constant profiles, C = d · [Σ\_i (y\_i − t\_i)² + d Σ\_i (y\_i − y\_{i+1})²], which is d times the social cost of the directed n-cycle with arc weight d. So PoA(G\_{n,d}) ≥ PoA(weighted cycle C\_n, weight d).

*Weighted cycle.* For the mode t\_k = Re(e^{ikθ}), θ = 2π/n, the equilibrium is y = t/(1 + d − d e^{iθ}) mode-wise and the optimum minimises |z − t|² + dδ|z|² mode-wise. Hence

C(NE) = |t|² (d² + d)δ / (1 + dδ + d²δ),  OPT = |t|² dδ / (1 + dδ),

and the ratio is (d+1)(1 + dδ)/(1 + (d+d²)δ). (For d = 1 this is BKO's cycle, ratio → 2.) This matches the numerical PoA of G\_{n,d} exactly (e.g. d = 2, n = 100: 2.9537; d = 3, n = 100: 3.8643).

*An elementary second proof (no Fourier).* For any equilibrium y of the weight-d cycle, put g\_i = y\_i − y\_{i+1} (Σ g\_i = 0). Then s\_i − y\_i = d g\_i, C(y) = (d² + d) Σ g\_i², and taking z = s,
C(s) = d Σ (g\_i + d(g\_i − g\_{i+1}))² = d [Σ g\_i² + (d + d²) Σ (g\_i − g\_{i+1})²],
using Σ g\_i(g\_i − g\_{i+1}) = ½ Σ (g\_i − g\_{i+1})². So PoA ≥ (d+1) Σg² / (Σg² + d(d+1) Σ(Δg)²), and a slowly varying g (e.g. a triangle wave of height K, Σg² ∼ K³, Σ(Δg)² ∼ K) gives ratios → d + 1.

## Checks
- scripts/poa.py: PoA as a generalised eigenvalue problem; directed cycles reproduce BKO's 2(1+δ)/(1+2δ); the blow-ups match the formula above to many digits.
- Theorem 2 certificate checked in exact integer arithmetic (Python) and in Lean.

## Lean (complete; Lean 4 + Mathlib, no sorry, axioms propext, Classical.choice, Quot.sound)
- lean/EulerianPoATight.lean (368 lines), over the reals, with cost, social cost and Nash equilibrium defined for a general weighted digraph as in the paper:
  - `poa_le`: BKO's upper bound, re-proved (credit to Bindel–Kleinberg–Oren): on a 0/1, loop-free digraph with in-degree = out-degree ≤ Δ, every Nash equilibrium y has C(y) ≤ (Δ+1)·C(z) for every profile z. (Route: Nash ⇒ first-order condition; the exact identity |z−s|² + Q(z) + |Lᵀz|² = C(y) + |(I+Lᵀ)z − y|²; Cauchy–Schwarz |Lᵀz|² ≤ Δ·Q(z).)
  - `tight`: for every d ≥ 1 and ε > 0 there is k with the blow-up of the directed (k+2)-cycle simple, loop-free, in- and out-degree d (`SimpleRegularEulerian`), opinions s, a Nash equilibrium y and a profile z with C(z) > 0 and C(y) > (d+1−ε)·C(z). (Route: the elementary identity of the second proof, with a triangle-wave equilibrium and z = s.)
  - `exactly_delta_plus_one`: both together.
- lean/EulerianPoA.lean (94 lines): Theorem 2, `BKO.eulerian` and `BKO.poa_gt_two` with exact rational data.

## Earlier claims searched (29 Dec 2026)

No earlier answer was found. The journal version (GEB 2015) still lists both questions as open. Of the about 290 works citing either version (OpenAlex), the 121 available on arXiv were searched in full text for "Eulerian": only Chen, Chen and Lu (2016) discuss the price of anarchy of Eulerian graphs, and they recover the upper bound without settling tightness. Also searched: GitHub issues, repositories and code for the arXiv id and title, indexes of AI-written preprints and results, DataCite, and a web search. Sigal Oren's PhD thesis was not found online.
