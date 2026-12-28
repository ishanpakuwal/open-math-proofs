# The Z-channel generalized sphere packing bound for every radius

**AI-assisted proof (Claude)**

## The question

Fazeli, Vardy and Yaakobi, *Generalized Sphere Packing Bound* (arXiv:1401.6496; IEEE Trans. Inform. Theory 61(5), 2015, 2313–2334), bound the size of codes for the Z channel by the fractional transversal number τ\*(H(G_Z, r)) of the hypergraph of error balls. A word x ∈ {0,1}^n can be received as any y ≤ x obtained by turning at most r ones into zeros. Their Theorem 9 gives the optimal fractional transversal of the reduced linear program (7):

- w\*_0 = 1;
- w\*_k = (1 − Σ_{i=1}^{r} C(k+r, r−i) w\*_{k+i}) / C(k+r, r) for 1 ≤ k ≤ n−r;
- w\*_k = 0 for k > n−r.

They proved this only for r ≤ 20, by checking nonnegativity and a dual certificate by computer, and wrote (Section IV.A): "we conjecture that w\* is the optimal transversal weight for all radius r ∈ ℕ. One can apply the method to derive the proof for larger r." So their method can settle any one further radius by another computation; what is new here is a single argument for every r.

## Result

The conjecture holds for every n and every r. The weights x ↦ w\*_{|x|} form an optimal fractional transversal of the full hypergraph of Z-channel balls (LP (3), over all 2^n words), and

τ\*(H(G_Z, r)) = Σ_{j=0}^{n} C(n, j) w\*_j.

## How it is proved

1. **w\* ≥ 0 (primal feasibility).** Multiply the equation for k by C(k+r+1, r) and the equation for k+1 by C(k+r, r−1), and subtract. The constant becomes C(k+r+1, r) − C(k+r, r−1) = C(k+r, r) > 0, and each later weight w\*_{k+i+1} (1 ≤ i ≤ r−1) gets the coefficient C(k+r, r−1)·C(k+r+1, r−i) − C(k+r+1, r)·C(k+r, r−i−1) ≥ 0, which follows from (N+1)·C(N, s) = (s+1)·C(N+1, s+1). The last weight w\*_{k+r+1} keeps a nonnegative coefficient. Downward induction on k gives w\*_k ≥ 0. With the definition, every constraint of (7) holds, with equality for weights r+1, …, n.
2. **A dual solution y ≥ 0.** Define y by the column equations of the dual of (7): y_0 = 1; C(j+r, j) y_j = C(n, j) − Σ_{1≤k<j} C(k+r, j) y_k for 1 ≤ j ≤ n−r; y_j = C(n, j) − Σ_{1≤k≤n−r} C(k+r, j) y_k for j > n−r (these are the multipliers of the constraints w_j ≥ 0). One substitution of the equation for j−1 into the one for j shows y_j ≥ 0 for j ≤ n−r, using j·C(M, j) = (M−j+1)·C(M, j−1). For j > n−r, substituting the equation for n−r shows y_j ≥ 0, using that C(M, j)/C(M, p) grows with M when j ≥ p.
3. **Weak duality.** For every W, the objective Σ C(n,j) W_j equals y_0·(constraint 0) + Σ_k y_k·(constraint k+r) + Σ_{j>n−r} y_j W_j. Applied to a feasible W and to w\* (where all these constraints are tight), this gives Σ C(n,j) W_j ≥ Σ C(n,j) w\*_j.
4. **From (7) to the full LP (3).** Average any fractional transversal over each weight class. Summing the ball constraints over all words of weight ℓ and counting supersets with C(n−j, ℓ−j)·C(n, j) = C(n, ℓ)·C(ℓ, j) gives a feasible point of (7) with the same value.

The two substitutions replace the paper's computer checks (nonnegativity of w\* and of the dual) by one argument for all r.

## Lean

`lean/ZChannelSpherePacking.lean` (606 lines, Lean 4 with Mathlib) proves everything above, with nothing assumed:

```
theorem ZChannel.fvy_conjecture (n r : ℕ) :
    IsFracTransversal r (fun x : Finset (Fin n) => wstar n r x.card) ∧
    (∀ w : Finset (Fin n) → ℝ, IsFracTransversal r w →
      ∑ x : Finset (Fin n), wstar n r x.card ≤ ∑ x, w x) ∧
    ∑ x : Finset (Fin n), wstar n r x.card =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * wstar n r j
```

Here a word is the set of its one-positions, `ball r x = {y ⊆ x : |x| ≤ |y| + r}`, `IsFracTransversal r w` means w ≥ 0 and Σ_{y ∈ ball r x} w y ≥ 1 for every x, and `wstar` is the recursion (8) verbatim. `reduced_optimal` is the same statement for LP (7). `#print axioms` gives only `propext`, `Classical.choice`, `Quot.sound`. It compiles in about 30 seconds.

`check.py` confirms the optimality in exact fractions for r ≤ 10 and n ≤ 30 (`check_output.txt`). An earlier computation also agreed for r ≤ 14 and n ≤ 60 (dual y ≥ 0 for r ≤ 13, n < 55).

## Earlier claims

No earlier claim of the all-r case was found: GitHub issues, repositories, READMEs and code (arXiv id, authors, "generalized sphere packing", "Z-channel" with "transversal"); the large claim collections; Z. He's catalogue; the open-math-swarm candidate list; DataCite (authors and topic words); and the titles of the 53 citing works listed by OpenAlex. Cullina–Kiyavash (arXiv 1405.1464) and later papers use the method for other channels. The journal version (IEEE TIT 2015) was read through an automatic summary of [the authors' copy](https://yaakobi.net.technion.ac.il/files/2015/11/15_GSPB_IT15.pdf), not line by line. It still says "we conjecture that w\* is the optimal transversal weight for all radii", and proves nonnegativity by hand only for k ≥ 3r − 1, with the remaining cases checked by computer for r ≤ 20. The arXiv version (v1, the only one) states the same conjecture.
