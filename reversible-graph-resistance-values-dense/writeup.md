# The normalised resistance R_π of reversible graphs is dense in the positive reals

**AI-assisted proof (Claude)**

## Question
A. Georgakopoulos, "On walk-regular graphs and graphs with symmetric hitting times" (arXiv:1211.5689, 2012), Problem 2.2: for a reversible graph G (hitting times symmetric, H_xy = H_yx), R_d(v) = Σ_w d(w) r(v,w) does not depend on v, and R_π(G) = R_d(G)/2m. The paper asks: "Which (rational) numbers appear as R_π(G) for some reversible graph G? Are they dense in the positive reals?" It notes that R_π(C_n) = Θ(n) and prints R_π(K_n) = 2/n². Its own definition gives R_π(K_n) = 2(n−1)/n² (our formula gives the same at b = 3, a = 1, where C_3[K_1] = K_3: 4/9). This changes nothing in the question.

## Result
Yes, they are dense. For a ≥ 1, b ≥ 3 let G_{a,b} = C_b[K_a], the cycle C_b with every vertex replaced by a clique K_a and all edges between cliques of adjacent cycle vertices (lexicographic product). It is vertex-transitive, hence walk-regular, hence reversible (the paper states that walk-regular graphs are reversible, citing its reference [CTree]; the Lean file proves directly that this family has symmetric hitting times), and

  R_π(C_b[K_a]) = (b² − 1)/(6a²b) + 2(a − 1)/(3a²).

For fixed a the values in b form an increasing sequence with gaps (1/(6a²))(1 + 1/(b(b+1))) ≤ 1/(3a²), starting below 1/a and going to infinity. So every interval (x, x + ε) with x > 0 contains a value once a > max(1/x, 1/√(3ε)). Hence {R_π(G)} is dense in (0, ∞).

## Proof of the formula
For a regular reversible graph on n vertices (in particular a vertex-transitive one), R_d(v) = d·Σ_w r(v,w) does not depend on v, so Σ_w r(v,w) is the same for all v. Because of that constancy, R_π = (1/n)Σ_w r(v,w) = (2/n²)Kf(G) = (2/n) Σ_{λ≠0} 1/λ over the nonzero Laplacian eigenvalues.
Laplacian spectrum of G[K_a] for a d-regular G on n vertices with Laplacian eigenvalues θ: vectors constant on each clique give aθ; vectors summing to zero on one clique and zero elsewhere give (a − 1 + da) + 1 = a(d + 1), multiplicity n(a − 1). With G = C_b (d = 2, Σ_{θ≠0} 1/θ = (b² − 1)/12):
  R_π = (2/(ab)) [ (b² − 1)/(12a) + b(a − 1)/(3a) ], which is the formula.
Checked numerically from the definition (effective resistances, R_d/2m) for (a,b) = (2,5), (3,4), (2,7), (4,9): scripts/check.py.
General form: R_π(G[K_a]) = R_π(G)/a² + 2(a−1)/(a²(d+1)), and R_π(G[K̄_a]) = R_π(G)/a² + 2(a−1)/(a²d).

## Lean
lean/ReversibleResistanceDense.lean (658 lines; compiles on its own with `lake env lean` inside a Mathlib v4.36.0 checkout; axioms propext, Classical.choice, Quot.sound; no sorry, no native_decide). Complete:
- The graph C_B[K_a] on Fin B × Fin a (B = n+3, a = k+1), with adjacency symmetric, 0/1 and loopless (A_symm, A01, A_irrefl).
- Effective resistance defined from the graph: r(v,w) = φ(v) − φ(w) for any φ with Lφ = e_v − e_w; it does not depend on the choice of φ (pot_unique, by symmetry of L). R_d(v) = Σ_w d(w) r(v,w) and R_π(v) = R_d(v)/Σ_x d(x).
- An explicit potential (cycle part from the function p(B−p)/(2B), plus a clique correction), so r is given in closed form (phi_pot, res_formula).
- Rpi_formula: R_π(v) = (B²−1)/(6a²B) + 2(a−1)/(3a²) for every vertex v.
- Rd_const: R_d(v) is the same for every vertex.
- hit_symm: hitting times are symmetric, H(x,y) = H(y,x) for all vertices, so the graphs are reversible in the paper's sense. The hitting time is defined by its standard linear equations (h(y) = 0 and deg(x)h(x) = deg(x) + Σ_w A(x,w)h(w) for x ≠ y), not through a Markov chain. Uniqueness is by the maximum principle (walking along the cycle to y); existence follows because the linear map is injective, hence surjective, in finite dimension. Symmetry comes from an automorphism swapping x and y: the reflection i ↦ i_x + i_y − i of cycle positions with the transposition of the two clique indices.
- dense_reversible: for every x > 0 and ε > 0 there is a graph C_B[K_a] with symmetric hitting times and constant R_d whose R_π is within ε of x.
No cited equivalence is needed any more.
- dense_values: for every x > 0 and ε > 0 there are B ≥ 3, a ≥ 1 with |R_π(C_B[K_a]) − x| < ε.
The Lean proof uses the explicit potential, not the spectrum.

## Still open
Which rationals occur exactly (all positive rationals?). C_b[K_a] can't give them all: its numerator b² − 1 + 4b(a − 1) is coprime to b, so b always stays in the denominator. A 30-minute search found no integer value and very few values with small denominators. It covered:
- circulants up to 40 vertices (up to 4 generators);
- lexicographic products G[H] of circulants, including H empty, where R_π(G[H]) = R_π(G)/c² + (2/c) Σ_{η≠0} 1/(η + d_G c);
- Cartesian products of two circulants up to 20 vertices each.
The only values with denominator ≤ 12 were 1/12, 1/10, 1/8, 1/6, 1/4, 3/8, 4/9, 1/2, 5/8, 4/5, 8/7 and 20/11 (scripts/circ.py, scripts/lexs.py). Left open.

## Earlier claims

- We found no earlier answer to either half of Problem 2.2 (searched 1 January 2027). arXiv 1211.5689 has only version 1, and we found no journal version.
- Searched: the 12 OpenAlex citers of the paper, including Miezaki–Tamura (arXiv 2608.11734, which cites it only for symmetry of hitting times on walk-regular graphs) and two papers on Kemeny's constant and the Kirchhoff index of clusters of highly symmetric graphs (abstracts only); GitHub issue, README and code searches (arXiv id, author, "symmetric hitting times", "walk-regular" with "resistance"); the public collections of AI-written results we know of; Z. He's preprint index; isitsolved/journal; blakestone-x/math. RyGuy108/conjecture-lab answers the paper's other question (Problem 2.1, non-regular reversible graphs), not this one.
- Not read: X. Sun's Pittsburgh PhD thesis *Chung–Yau invariants and random walk on graphs* (2020), which has a chapter on graphs with symmetric hitting times; the file could not be downloaded from here.

## Rerunning the checks

`python3 scripts/check.py` (needs networkx and numpy) compares the formula with R\_π computed from effective resistances; `scripts/circ.py` and `scripts/lexs.py` are the searches described under "Still open".
