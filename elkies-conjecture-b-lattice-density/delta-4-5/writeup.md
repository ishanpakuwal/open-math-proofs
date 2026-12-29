# Elkies' Δ₄(5) is strictly below 8/11

**AI-assisted proof (Claude)**

This is a further result for [result 187](../writeup.md) (Elkies' Conjecture B), with the same definitions.

**Source.** N. D. Elkies, *The still-Life density problem and its generalizations*, arXiv math/9905194 (1999), §5. Δₖ(n) is the largest upper density of a set S ⊆ ℤᵏ in which every point of S has at most n of its 2k unit neighbours in S. Elkies proves Δₖ(n) ≤ 2k/(4k − n) and determines every Δₖ(n) with k ≤ 4, apart from the cases of his Conjecture B and Δ₄(5). Of that one he writes: "it seems unlikely that Δ₄(5) = 8/11."

## Result

**Theorem.** 7/10 ≤ Δ₄(5) ≤ 8/11 − 1/2816 < 8/11.

So Elkies' guess is right. Before this, the best known bounds were 2/3 = Δ₄(4) ≤ Δ₄(5) ≤ 8/11.

## Upper bound

Let S ⊆ ℤ⁴ have maximum degree at most 5, and let T = ℤ⁴ ∖ S.

*Slack.* For x ∈ S, let a(x) = (number of T-neighbours of x) − 3 ≥ 0. For y ∈ T, let b(y) = 8 − (number of S-neighbours of y) ≥ 0. Call a point *tight* if its slack is 0.

*Counting.* Count the S–T edges inside a box B of side length L. This gives
  3|S ∩ B| + Σ a = 8|T ∩ B| − Σ b + O(L³).
Hence 11|S ∩ B| = 8|B| − (Σa + Σb) + O(L³).

*No tight window.* If all 4⁴ interior points of a 6 × 6 × 6 × 6 window are tight, then T restricted to the window satisfies two conditions at every interior point: a point of T has no neighbour in T, and a point of S has exactly 3 neighbours in T. A SAT solver shows that no 0/1 assignment on the 6⁴ window satisfies these conditions. Two solvers (CaDiCaL and Glucose) with two cardinality encodings agree. The same constraints are satisfiable on a 5⁴ window.

*Conclusion.* Whether a point is tight depends only on S, not on any window. So the SAT result says: every block of 4⁴ points (a translate of {0,1,2,3}⁴) contains a point that is not tight, because otherwise the 6⁴ window around that block would satisfy the constraints. Tile B by disjoint 4⁴ blocks. Each block contains a point with slack at least 1, so Σa + Σb ≥ |B|/4⁴ − O(L³). Therefore |S ∩ B|/|B| ≤ (8 − 1/256)/11 + O(1/L), and
  Δ₄(5) ≤ 8/11 − 1/2816.

Equivalently, ℤ⁴ has no perfect 2-colouring with parameter matrix [[0, 8], [3, 5]]: an independent set T in which every other point has exactly 3 neighbours in T. Equality in Elkies' bound would need exactly such a colouring. Such colourings do exist in ℤ⁵: Khoroshilova's sufficient condition n ≥ (a + b − gcd(a, b))/2 for perfect 2-colourings of the n-dimensional grid (as cited in the zbMATH review of Dorbec, Gravier, Honkala and Mollard) gives n ≥ 5 for (a, b) = (8, 3). So dimension 4 is the first where this colouring fails to exist.

## Lower bound

S = {x ∈ ℤ⁴ : x₁ + 2x₂ + 6x₃ + 8x₄ mod 20 ∈ {2,3,4,6,7,8,10,11,13,14,15,17,18,19}}.

Each point of S has at most 5 neighbours in S (an exact check over the 20 residues), and S has density 14/20 = 7/10. A search over sets of the form {Σcᵢxᵢ mod m ∈ R} with m ≤ 20 found nothing denser. The search for larger m was stopped before it finished.

## What stays open

The exact value of Δ₄(5), now known to lie in [0.7, 0.72692].

## Files

- `scripts/box_sat.py`: the window SAT check. `python3 box_sat.py 6 4 3` prints False (unsatisfiable), and `5 4 3` prints True.
- `scripts/check_lower.py`: checks the 7/10 set.
- `scripts/gen_lrat.py`: our own DPLL solver for the 6⁴ window. `python3 gen_lrat.py 6 0` writes the formula (`full.cnf`, 27,136 clauses: for each of the 256 interior points, 8 clauses "a T point has no T neighbour", 70 clauses "an S point has at most 3 T neighbours" and 28 clauses "an S point has at least 3 T neighbours") and a refutation certificate in LRAT format (`full.lrat`, 17,905 steps). These are `lean/delta45_window.cnf` and `lean/delta45_window.lrat`.
- `lean/`: the Lean proof, as a Lake project. Run `lake exe cache get` and `lake build` in that folder (about 3 minutes); the two certificate files are read from it.

## Lean

`lean/ElkiesDelta45.lean` (2,065 lines, Lean 4.36.0 with Mathlib) proves both bounds in full. Its first part is the file for Conjecture B unchanged, so the definitions are the same: `nbrs`, `MaxDegLE` (every point of S has at most n unit neighbours in S, counted with `encard`), `upperDensity` (limsup over the boxes |xᵢ| < r) and `Delta k n` (the supremum of the upper densities). The main theorems:

- `Elkies.Delta_4_5_bounds : 7 / 10 ≤ Delta 4 5 ∧ Delta 4 5 ≤ 8 / 11 - 1 / 2816`
- `Elkies.Delta_4_5_lt : Delta 4 5 < 8 / 11`

How the SAT step is checked. The command `lrat_core` reads the two certificate files and calls Mathlib's LRAT checker (`Mathlib.Tactic.Sat.fromLRATAux`), which builds a proof term that the Lean kernel checks: `windowRefuted` says that no assignment satisfies the formula. A second kernel check, `windowCtx_eq`, shows that the formula read from the file is exactly the clause list `allClauses` written out in Lean. Nothing from the files is trusted beyond what the kernel checks. Then `clauses_ok` proves, clause by clause type, that the T-assignment of any S with all 4⁴ block points tight satisfies `allClauses`, which gives `exists_not_tight` (every translate of {0,1,2,3}⁴ has a non-tight point). The slack count (`local_count`) is done on cubes of side 4m, with the edges leaving the cube bounded by the boundary layer, and the limit m → ∞ gives the constant 1/2816. The lower bound is `Delta_4_5_ge`, with the residue check done by `decide`.

No `native_decide`, `bv_decide` or `sorry`. `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound` (the certificate theorems use only `propext`). A clean build takes about 4 minutes, most of it the certificate check.

## Earlier claims

None found (29 Dec 2026). Checked: the 11 works citing Elkies' paper in OpenAlex (by title; Salo–Törmä read), GitHub code, issue and README searches, indexes of AI-written preprints and results, and the maomlab Life-density repository, which works only on two-dimensional Life questions. For the colouring form: Mogilnykh–Vasil'eva ([arXiv 2505.09893](https://arxiv.org/abs/2505.09893)) classify the 1-null completely regular codes (codes with no two adjacent points) in ℤ³ and rule out some 2-null ones in ℤ⁴, which does not cover this case. Mogilnykh ([arXiv 2610.41716](https://arxiv.org/abs/2610.41716)) lists the completely regular codes in the tori (ℤ/q)⁴ for q ≤ 7, with none of these parameters, and calls the infinite four-dimensional grid open. Avgustinovich–Vasil'eva ([arXiv 1412.7665](https://arxiv.org/abs/1412.7665)) give general restrictions for ℤⁿ. Not read: P. Dorbec, S. Gravier, I. Honkala and M. Mollard, *Weighted codes in Lee metrics* (Des. Codes Cryptogr. 52, 2009), which proves existence and non-existence results for these colourings in every dimension. No copy could be opened, and no later paper reports this case as settled. If it does cover the case, the colouring statement is theirs.
