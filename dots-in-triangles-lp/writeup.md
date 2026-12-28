# The LP Conjecture for putting dots in triangles

**AI-assisted proof (Claude)**

## The question

Blackburn, Paterson and Stinson, "Putting dots in triangles" (arXiv 0910.4325; J. Combin. Math. Combin. Comput. 78, 2011), study the triangular array of cells (i, j) with 1 ≤ j ≤ i ≤ n. A dot set may have at most one dot in each row, each column and each diagonal (cells with fixed i − j). Their LP relaxation gives each cell a weight x(i, j) ≥ 0 with every row, column and diagonal sum at most 1, and LP(n) is the largest possible total weight.

Their Conjecture 3.1 (the "LP Conjecture") says:

- LP(3t) = 2t + t/(3t+1),
- LP(3t+1) = 2t + 1 (proved in the paper),
- LP(3t+2) = 2t + 1 + (2t+1)/(3t+2).

## Result

The conjecture is true for every n ≥ 1. The upper bound LP(n) ≤ LPf(n) is already in the paper (Lemma 3.5, dual solutions for all n). What is new here is the matching primal (feasible) solution for n = 3t and n = 3t+2, which the authors said they lacked and expected to be messy. The whole statement is proved in Lean 4 with Mathlib, with nothing assumed.

## Proof

Write a cell in barycentric coordinates a = i − j (its diagonal), b = j − 1 (its column) and c = n − i (its row), so a + b + c = m = n − 1. Rows, columns and diagonals are then the lines a = v, b = v and c = v, and the problem is symmetric in the three coordinates.

**Upper bound (dual solution; this is the paper's Lemma 3.5).** Take k = 2t and D = 3t+1 when n = 3t, k = 2t and D = 3t when n = 3t+1, and k = 2t+1 and D = 3t+2 when n = 3t+2; in each case D = 3k − m. Give every line with value v the dual weight y(v) = max(0, (k − v)/D). For any cell, y(a) + y(b) + y(c) ≥ ((k−a) + (k−b) + (k−c))/D = (3k − m)/D = 1, so y covers every cell, and the total LP weight is at most 3 Σ_v y(v) = 3k(k+1)/(2D). This equals the three conjectured values.

**Lower bound (primal solution).** Use an additive weighting x(a, b, c) = g(a) + g(b) + g(c) on cells with max(a, b, c) ≤ k, and 0 elsewhere:

- n = 3t: g(t+i) = (3i+1)/(t(3t+1)) for 0 ≤ i < t, g(2t) = 1/(3t+1), and g = 0 below t.
- n = 3t+2: g(t+i) = (3i−1)/((t+1)(3t+2)) for 1 ≤ i ≤ t, g(2t+1) = (2t+1)/((t+1)(3t+2)), and g = 0 up to t.
- n = 3t+1: g(t+i) = i/(t(t+1)) for 0 ≤ i ≤ t, and g = 0 elsewhere.

By symmetry every line sum has the same form, (number of cells on the line) · g(v) + 2 Σ g(w) over a window of w. With the partial sums of g in closed form (for n = 3t, Σ_{w<t+s} g(w) = s(3s−1)/(2t(3t+1)) and the full sum is 1/2), every line with v < k sums to exactly 1, the line v = k sums to t/(3t+1), (2t+1)/(3t+2) or 1 respectively, and lines with v > k are empty. So the solution is feasible and its total is the conjectured value, which matches the dual bound.

## Lean

`lean/DotsInTrianglesLP.lean` (about 720 lines, Lean 4.36 with Mathlib). The definitions are:

- `Dots.cells n`: pairs (i, j) with 1 ≤ j ≤ i ≤ n;
- `Dots.Feasible n x`: x ≥ 0 on the cells, and every row, column and diagonal sum is at most 1;
- `Dots.LP n`: the supremum of the totals of feasible x.

Main theorem:

```lean
theorem lp_conjecture (t : ℕ) :
    (1 ≤ t → Dots.LP (3 * t) = 2 * t + (t : ℝ) / (3 * t + 1)) ∧
    Dots.LP (3 * t + 1) = 2 * t + 1 ∧
    Dots.LP (3 * t + 2) = 2 * t + 1 + (2 * t + 1 : ℝ) / (3 * t + 2)
```

which covers every n ≥ 1, with the separate theorems `Dots.LP_three_mul`, `Dots.LP_three_mul_add_one`, `Dots.LP_three_mul_add_two` and `Dots.LP_one`. The Lean file proves the dual bound too, so it does not rely on the paper. `#print axioms lp_conjecture` gives only propext, Classical.choice and Quot.sound, and the file has no sorry. The proof also shows that the supremum is attained.

## Checks

- `lp_check.py`: the LP solved numerically (scipy) agrees with the formulas for n ≤ 19.
- `exact_check.py`: the primal weightings checked in exact rational arithmetic for t < 30.

## Earlier work

Blackburn, Paterson and Stinson proved the upper bound for every n (Lemma 3.5; the dual above is theirs) and the whole case n = 3t+1. The new part is the primal solutions for n = 3t and n = 3t+2. A search of GitHub (repositories, code, issues), Zenodo/DataCite, a large index of AI-written preprints and the web found no earlier claim of the other two cases. Ahadi et al. (arXiv 2102.00535) do not treat this LP.

The result is about the LP relaxation only.
