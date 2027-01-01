# Iterative Local Voting with exact local maximisation need not reach the social optimum

**AI-assisted proof (Claude)**

## The question

Garg, Kamble, Goel, Marn and Munagala, *Iterative Local Voting for Collective Decision-making in Continuous Spaces* (arXiv 1702.07984 v3; JAIR 64, 2019), Algorithm 1: at step t a random voter v_t is drawn, r_t = r_0/t, and the current point x_{t−1} is replaced by the voter's favourite point in the L_q ball of radius r_t around it, then projected onto X. Voter v has utility −‖x − x_v‖_p. Under Model A the voter returns exactly that favourite point. Under Model B she moves to the ball's boundary along her gradient.

They prove convergence to the social optimum (the minimiser of E_v‖x − x_v‖_p) for (p,q) = (2,2), (1,∞), (∞,1) under both models (Theorem 1), and for every dual pair 1/p + 1/q = 1 under Model B (Theorem 2). Table 1 has "?" for Model A with general dual (p,q). The text says: "Whether such a result holds for general (p, q) ... is an open question", and "we leave the convergence to the societal optimum for general (p, q) as an open question." The JAIR version, read through WebFetch, has the same "?" and the same sentences. The cases p = 1 and p = ∞ are settled by their Theorem 1, so the open cell is 1 < p < ∞ with p ≠ 2.

## The answer

No, for every p in (1,∞) other than 2. In dimension 2 there is a voter distribution satisfying their conditions C1 to C3 for which Model A ILV converges to the social optimum with probability 0. (For p = 2 the two models coincide, and their Theorem 1 applies.) The whole statement is proved in Lean; see the last sections.

## The example

Let q = p/(p−1). Put voter mass near three points: (2,1) and (1,2) with weight w each, and (−1,−1) with weight 1 − 2w. First treat them as atoms.

**Directions at the origin.** For a voter at x_v, with u = x − x_v, the gradient of the cost ‖x − x_v‖_p is g_i = sign(u_i)|u_i|^{p−1}/‖u‖_p^{p−1}, and ‖g‖_q = 1.

- Model B moves along −g.
- Model A, for a small radius r, moves the point by about r·d. Here d is the point of the unit L_q ball that minimises g·d, which is d_i = −sign(g_i)|g_i|^{p−1}/‖g‖_p^{p−1}. Hence d_i is proportional to −sign(u_i)|u_i|^{(p−1)²}.

At x = 0, write h(s) = (2^s + 1)/‖(2^s, 1)‖_q for s > 0.

- The voters at (2,1) and (1,2) together give w·h(p−1)·(1,1) in Model B and w·h((p−1)²)·(1,1) in Model A.
- The voter at (−1,−1) gives −2^{−1/q}·(1,1) in both models, times its weight 1 − 2w.

**Choice of w.** Take w so that w·h(p−1) = (1 − 2w)·2^{−1/q}. Then w lies in (0, 1/2), the Model B field vanishes at 0, and the Model A drift at 0 is w·(h((p−1)²) − h(p−1))·(1,1).

**h is strictly decreasing.** With a = 2^s > 1, d/da ln h = 1/(a+1) − a^{q−1}/(a^q+1) = (1 − a^{q−1})/((a+1)(a^q+1)) < 0. For p > 1, (p−1)² ≠ p−1 exactly when p ≠ 2. So the Model A drift at the social optimum is non-zero for every p ≠ 2: it points along (1,1) when p < 2 and along −(1,1) when p > 2. For p = 3 this can be checked by hand: h(2)³ = 125/81 ≈ 1.543 and h(4)³ = 4913/4225 ≈ 1.163.

**Densities (C3).** Replace each atom by the uniform distribution on the square of side 2ε around it, with ε ≤ 1/4. By the symmetry (a,b) ↦ (b,a), which swaps the first two squares and fixes the third, the mean gradient at 0 has equal coordinates, so one choice of w(ε) makes it exactly 0. As ε → 0 the mean gradient and mean Model A direction over each square tend to their values at the centre (the integrands are bounded and continuous at the centres), so w(ε) tends to the atomic w and the mean Model A drift κ(ε) = E_v[d_1 + d_2] at 0 tends to 2c(h((p−1)²) − h(p−1))/(2c + h(p−1)), with c = 2^{−1/q}, which is non-zero. Fix such an ε with w(ε) in (0, 1/2) and κ(ε) ≠ 0.

- C1: X = [−2,3]², which contains every square and has 0 in its interior.
- C2 and C3: ideal points are i.i.d. with a density at most a constant times Lebesgue measure, supported in X.
- The social optimum is 0, and it is unique. Since the mean gradient vanishes at 0, the tangent inequality ‖u + y‖_p ≥ ‖u‖_p + g(u)·y gives E‖x − x_v‖_p ≥ E‖x_v‖_p. For x ≠ 0 the line through 0 and x misses one of the first two squares entirely, and on that square the tangent inequality is strict (equality would force x − x_v to be a non-negative multiple of −x_v), so the inequality is strict.

## Iterates do not converge to the optimum

The process is the paper's: x_0 ∈ X fixed, r_t = r_0/t, voter v_t returns a favourite point x'_t of ‖· − x_{v_t}‖_p in the L_q ball of radius r_t around x_{t−1} (any tie-breaking), and x_t is the projection of x'_t onto X.

1. The favourite point is unique (‖·‖_p is strictly convex along non-parallel directions), depends continuously on the voter, and lies coordinatewise between x_{t−1} and x_{v_t}. So when x_{t−1} and the voter are in X the projection does nothing, and x_t = x_{t−1} + r_t z_t with ‖z_t‖_q ≤ 1.
2. Near 0, every voter is at distance at least 1/4 from the current point in each coordinate. A compactness argument shows that the exact favourite direction z is within any δ of the first-order direction d(v, x) once r is small, uniformly in such positions.
3. Let κ ≠ 0 be the mean Model A drift at 0 and Y_t = −sign(κ)(x_{t,1} + x_{t,2}). Its increments are bounded by 2r_0. Given the past, the new voter is independent, so E[Y_t − Y_{t−1} | F_{t−1}] = −r_t·sign(κ)(D(x_{t−1}) + error), where D is the mean first-order drift, which is continuous at 0 with D(0) = κ, and the error is at most 2δ when x_{t−1} is near 0 and t is large. With δ = |κ|/8 this is at most −r_t|κ|/4 near 0.
4. Doob's decomposition Y = M + A: the martingale M has bounded increments, so almost surely it does not tend to +∞. On the event x_t → 0, Y_t converges while A_t decreases to −∞ (Σ r_t = ∞), so M_t = Y_t − A_t tends to +∞. Hence that event has probability 0.

## Second theorem: Model A limits are directional equilibria

The same paper (Section 3.3, after Theorem 3) writes: "We further conjecture that even under voter Model A, if Algorithm 1 converges, the fixed point is a Directional Equilibrium." A directional equilibrium is a point with G(x*) = 0, where G(x) = E_v[∇f_v(x)/‖∇f_v(x)‖_2]. Their Theorem 3 proves the Model B version with L2 balls, assuming G is uniformly continuous, in fixed-limit form: the process converges to a given non-equilibrium point with probability 0.

**Theorem 2.** Model A with L2 balls, r_t = r_0/t, projection onto X as in Algorithm 1, any tie-breaking among favourite points. Call an interior point y of X *regular* if almost every voter's utility is strictly differentiable at y with non-zero gradient. Then, almost surely: if the iterates converge to a regular point, that point is a directional equilibrium. Equivalently, for any set U of regular points with G ≠ 0, P(x_t converges to a point of U) = 0. No continuity of G and no concavity are needed.

Which utilities are covered. For L^p utilities −‖x − x_v‖_p with 1 < p < ∞, the function is continuously differentiable, hence strictly differentiable, wherever x ≠ x_v, with non-zero gradient. For weighted Euclidean utilities with positive weights, the same holds wherever no block of x equals the voter's block. With a voter density these exceptions have measure zero, so every interior point is regular.

How it is proved.
1. If f is ε-close to linear with gradient g on a ball of radius δ around y, the exact favourite step z in a ball of radius r inside it satisfies ‖z − g/‖g‖‖² ≤ 4ε/‖g‖.
2. Voters for which this fails at a given ε, or whose gradient is shorter than γ, have small total mass once δ is small.
3. With Y_t = −⟨e, x_t⟩ and e = G(y)/‖G(y)‖, the new voter's independence from the past gives E[Y_t − Y_{t−1} | F_{t−1}] ≤ −(5/8)‖G(y)‖ r_t on a whole ball B(y, η).
4. So the process stays in B(y, η) from some time on with probability 0: the martingale argument of the first theorem, where staying in the ball keeps Y bounded.
5. Countably many such balls cover U (every subset of a finite-dimensional space is Lindelöf).

Scope of Theorem 2:
- Interior points only. On the boundary of X the statement as written can fail even under Model B. The authors' formalisation repository already notes this (nikhgarg/AppliedModelingLib, docs/THEOREM3_CONSTRAINED_SPACE_SOURCE_NOTE.md: the boundary "can affect the conclusion"). That repository proves the Model B Theorem 3 and does not treat the Model A conjecture.
- Lean: ModelADE.lean (758 lines, standard axioms only), for any finite-dimensional real inner product space, any projection that fixes X and is 1-Lipschitz (the Euclidean projection onto a closed convex set is), i.i.d. voters, and a process adapted to their natural filtration.
  - `ILVDE.modelA_DE_random` is Theorem 2.
  - `ILVDE.modelA_DE_proj` is the fixed-limit form, and `ILVDE.modelA_DE_proj_local` the ball form.
  - `ILVDE.modelA_DE_local` uses only ‖x_t − x_{t−1}‖ ≤ r_t everywhere and a pure Model A step near y.
  - Main steps: `dir_close`, `measurableSet_Aset`, `exists_delta`, `exists_gamma`, `indep_next`, `drift_event_null_bdd`.
  - The sentence on which utilities are covered is by hand and is not part of the Lean statement: Lean takes regularity as a hypothesis.

## Numbers and simulation (evidence only)

- A triangle example with p = 3 (voter ideals uniform on the triangle (0,0), (1,0), (0,1)) shows the same effect. The optimum is about (0.3364, 0.3364), while the Model A drift vanishes near (0.3456, 0.3456), by quadrature and Monte Carlo.
- A direct simulation of Model A ILV (exact maximisation on the q-ball, r_0 = 0.5, 3·10⁵ steps) settled at (0.3458, 0.3455).
- For the atomic example, the Model A drift at 0 was evaluated for p = 1.2, 1.5, 1.9, 2.5, 3, 5, 10. It is non-zero in each case and zero at p = 2.

## Lean

ILVModelA.lean (2,493 lines, standard axioms only) proves the whole statement, with no step by hand.

- `ILV.modelA_not_optimal`: for every 1 < p < ∞ with p ≠ 2 there is a voter law μ on ℝ² with μ ≤ C·Lebesgue, μ(X^c) = 0 for the box X = [−2,3]², 0 in the interior of X, and 0 the unique minimiser of x ↦ E‖x − v‖_p; and for any probability space, i.i.d. voters V_t with law μ, r_0 > 0, x_0 ∈ X, and any process adapted to the voters' natural filtration with x_t = proj_X(x_{t−1} + r_t z_t), r_t = r_0/t, where x_{t−1} + r_t z_t is a favourite point of voter V_t in the L_q ball of radius r_t (any tie-breaking), P(x_t → 0) = 0. The docstring matches each hypothesis to C1 to C3, Definition 1, Model A and Algorithm 1.
- `ILV.modelA_process_exists`: such a process exists on any probability space with measurable voters (the favourite point is unique and continuous in the voter's position, hence measurable), so the theorem is not vacuous.
- Main steps: `h_strictAnti`, `h_ne` (the drift inequality), `holderDir_spec`, `holderDir_unique` (the minimiser of g·z on the q-ball), `tangent`, `tangent_strict`, `step_close` (exact versus first-order direction), `tendsto_unifQ` (limit over shrinking squares), `choice` (the choice of ε and w), `social_opt_strict`, `condExp_freeze` (conditional expectation with an independent new voter), `drift_event_null` (the martingale argument), `fav_unique`, `continuous_resp`, `fav_between`.

## Scope

- Dimension 2 suffices to answer the question. Higher dimensions are not treated here.
- The projection in Lean is the Euclidean projection onto the box, as in Algorithm 1. Lean also has the same conclusion for the process without projection (`process_not_converge`).
- The authors' own formalisation repository (nikhgarg/AppliedModelingLib, folder GKGMM19IterativeLocalVoting) covers Theorems 1 to 3 and Propositions 1 and 2, and does not treat this cell.

## Earlier claims

We found no earlier claim, for either theorem. Searched: OpenAlex title search, the citers of the JAIR version and of the WWW 2017 conference version, GitHub code, issue and README searches, the usual collections of AI-written results, Z. He's catalogue, and DataCite. The authors' own Lean formalisation of the paper (nikhgarg/AppliedModelingLib, GKGMM19IterativeLocalVoting) covers the proved results, not these two questions. We could not read Garg's Stanford thesis (2020, *Designing marketplaces and civic engagement platforms: learning, incentives, and pricing*).
