# Adding an arc can increase the distance Laplacian spectral radius of a digraph

**AI-assisted proof (Claude).** A hand proof, an exact computer check, and a full Lean 4 / Mathlib check (no `sorry`; only the standard axioms propext, Classical.choice, Quot.sound).

## The question

Hogben and Reinhart, *Spectra of variants of distance matrices of graphs and digraphs: a survey* (arXiv 2103.00647, v2 May 2021; published in La Matematica, 2022), Section 8.4:

> For a graph G, ρ(D^L(G)) ≥ ρ(D^L(G + (u,v))). This raises the analogous question for digraphs.
> **Question 8.12.** Is ρ(D^L(Γ)) ≥ ρ(D^L(Γ + (u,v))) for every digraph Γ?
> The answer to this question is yes for digraphs of order at most five [41].

The survey's conventions are used throughout. Γ is strongly connected. D(Γ) is the distance matrix, with d(u,v) the length of a shortest directed path from u to v. T(Γ) is the diagonal matrix of transmissions t(u) = Σ_v d(u,v), which are the row sums of D (out-transmissions). D^L = T − D, and ρ is the largest modulus of an eigenvalue.

**Answer: no.** The smallest counterexamples have 4 vertices.

**When it was posed, and how I checked it is still open.** It was posed in the survey of March 2021 (v2 May 2021). I searched GitHub code and issues, Zenodo, and the web (extended mode), using the question number, the survey's arXiv id and descriptive phrases. None of these turned up an answer or a correction. I could not reach the published journal version or Reinhart's thesis (the host was blocked), so it is possible the question was reworded there.

## The counterexample

Γ has vertices 0, 1, 2, 3 and arcs 1→0, 0→2, 2→1, 2→3 and 3→2. That is a directed triangle 1→0→2→1, with vertex 3 joined to 2 in both directions. Γ' = Γ + (0,1).

| | D | transmissions | D^L |
|---|---|---|---|
| Γ | [[0,2,1,2],[1,0,2,3],[2,1,0,1],[3,2,1,0]] | 5, 6, 4, 6 | [[5,-2,-1,-2],[-1,6,-2,-3],[-2,-1,4,-1],[-3,-2,-1,6]] |
| Γ' | [[0,1,1,2],[1,0,2,3],[2,1,0,1],[3,2,1,0]] | 4, 6, 4, 6 | [[4,-1,-1,-2],[-1,6,-2,-3],[-2,-1,4,-1],[-3,-2,-1,6]] |

Only d(0,1) changes, from 2 to 1, so only row 0 of D^L changes.

- det(xI − D^L(Γ)) = x(x − 8)(x² − 13x + 41). The eigenvalues are 0, (13 ± √5)/2 and 8, all real, so **ρ(D^L(Γ)) = 8**.
- det(xI − D^L(Γ')) = x(x − 6)(x² − 14x + 46). The eigenvalues are 0, 6 and 7 ± √3, so **ρ(D^L(Γ')) = 7 + √3 ≈ 8.732 > 8**.

The eigenvector of D^L(Γ') for 7 + √3 is (13, 29 + 22√3, −12 + 3√3, −28 − 19√3), which can be checked by hand.

**Why graphs and digraphs differ.** For a graph, D^L(G) − D^L(G+e) is the Laplacian of a graph with nonnegative edge weights, the decreases in distance. It is therefore positive semidefinite, and since D^L is symmetric, ρ can only drop. For a digraph the change is still a "Laplacian-type" perturbation. Here D^L(Γ') = D^L(Γ) − e₀(1, −1, 0, 0). But D^L is not symmetric, so there is no Rayleigh-quotient argument, and this one-row change pushes the top eigenvalue up.

## Further computation (exact characteristic polynomials, roots to 60 digits; not a proof)

- **3 vertices:** none of the 30 arc additions to strongly connected labelled digraphs increases ρ.
- **4 vertices:** 504 of the 7,440 arc additions increase ρ. This contradicts the survey's remark that the answer is "yes" up to order 5. Either the computation in [41] measured something else, or it had an error. I can't tell which without the code.
- **Larger digraphs:** take the directed cycle C_k with one extra vertex joined both ways to a vertex of the cycle. For every k from 3 to 12, some single arc raises ρ, by between 0.73 and 1.24. The example above is the case k = 3.

## Files

- `DLDigraph.lean` contains `answer_no`. It proves that every complex eigenvalue μ of D^L(Γ) has ‖μ‖ ≤ 8, that 7 + √3 is an eigenvalue of D^L(Γ'), and that 7 + √3 > 8. It also checks the two distance matrices against the arc lists through the shortest-path (Bellman) equations, using `decide`, and checks that D^L = T − D (`L1_def`, `L2_def`). The final theorem `question_8_12` also proves that these are the actual shortest-path distances and states the result for spectral radii; see the last section. The script check.py recomputes the distances independently.
- `check.py` and `check_output.txt` contain the exact characteristic polynomials (sympy), the exhaustive counts for 3 and 4 vertices, and the family above.

## Lean check

File: [DLDigraph.lean](DLDigraph.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean DLDigraph.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** the whole counterexample. `question_8_12` gives a digraph on four vertices and a new arc for which the spectral radius of the distance Laplacian strictly increases. The distances are proved to be least lengths of directed walks, and `radius1` says that the first radius is exactly 8.
- **Assumed:** nothing beyond Mathlib.
- **By hand only:** the counts over all small digraphs and the larger examples, which are computations.
