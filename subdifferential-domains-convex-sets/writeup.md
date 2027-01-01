# Not every convex set is the domain or range of a subdifferential (or of a maximally monotone operator)

**AI-assisted proof (Claude)**

**Source.** S. M. Moffat, W. M. Moursi, X. Wang, "Nearly convex sets: fine properties and domains or ranges of subdifferentials of convex functions", arXiv 1507.07145 (2015; journal version, p. 218, cited by Nam et al.). They close the paper with three questions:

- (i) Is every convex set a domain or range of a subdifferential mapping of a proper lsc convex function (or a maximally monotone operator) in R^n with n ≥ 2?
- (ii) Is every nearly convex set a domain or range of such a mapping?
- (iii) What is the intrinsic difference between the ranges of subdifferentials and the ranges of maximally monotone operators?

N. M. Nam, N. N. Thieu, N. D. Yen, "Near convexity and generalized differentiation", arXiv 2302.08986 (2023), p. 2: "to the best of our knowledge, the three questions raised by Moffat, Moursi, and Wang in [14, p. 218] ... have not been solved."

The same paper (Section 5, after Example 5.11) also says: "in general we do not know whether the recession cone of a nearly convex set is nearly convex."

**Theorem 1.** In R^n, the domain and the range of every maximally monotone operator are F_σ sets. (This covers ∂f for proper lsc convex f.) This is a short standard closed-graph argument, and we do not claim it is new; the point is to apply it to the questions above.

*Proof.* The graph G of a maximally monotone A is closed. dom A = ∪_k π_1(G ∩ (R^n × kB)), where B is the closed unit ball. Each set π_1(G ∩ (R^n × kB)) is closed: if x_j → x with (x_j, u_j) ∈ G and |u_j| ≤ k, a subsequence has u_j → u with |u| ≤ k, and (x, u) ∈ G. The range is the domain of A^{-1}, which is also maximally monotone. ∎

**Theorem 2.** For n ≥ 2 there is a convex set C ⊆ R^n that is neither the domain nor the range of any maximally monotone operator, so in particular not of any ∂f. So questions (i) and (ii) have the answer **no** (convex sets are nearly convex).

*Proof.* Let D be the open unit ball of R^n, Γ the circle {x : x1² + x2² = 1, x3 = ... = xn = 0} on its boundary, and S = {(cos 2πθ, sin 2πθ, 0, ..., 0) : θ ∈ (0, 1) irrational} ⊆ Γ. Set C = D ∪ S.

- C is convex: the open segment between two distinct points of the closed ball lies in D.
- C is not F_σ: otherwise S = C ∩ Γ is F_σ in Γ, hence in the open arc without (1, 0), which is homeomorphic to (0, 1) by θ. Then the irrationals in (0, 1) would be F_σ, so the rationals would be a dense countable G_δ, which Baire's theorem rules out.

By Theorem 1, C is not the domain or range of any maximally monotone operator. ∎

**Remark on the recession cone.** With the paper's definition rec E = {y : λy + E ⊆ E for all λ ≥ 0}, rec E is a convex cone for EVERY set E: it is closed under nonnegative scaling by definition, and if y1, y2 ∈ rec E then λ(y1 + y2) + E = λy1 + (λy2 + E) ⊆ λy1 + E ⊆ E. So rec E is always convex, hence nearly convex, and the question after Example 5.11 has the answer yes in one line.

**Theorem 3 (the F_σ condition is the only obstruction for the ball).** Let D be the open unit ball of R^n (n ≥ 1) and S a subset of the unit sphere. Then D ∪ S is the domain of ∂f for some proper lsc convex f if and only if S is F_σ. The same holds for ranges (ran ∂f* = dom ∂f).

*Proof.* Necessity is Theorem 1. For sufficiency write S = ∪_j K_j with K_j compact. Let σ_K be the support function of K, g(y) = −sqrt(1 − |y|²), and for |y| ≤ 1 put

  f(y) = max( g(y), sup_{j ≥ 0} (j + 1)·(σ_{K_j}(y) − 1) ),  f = +∞ outside the closed ball.

- f is convex and lsc (a supremum of continuous convex functions on the closed ball), and g ≤ f ≤ 0 there, since σ_K(y) ≤ |y| ≤ 1. So ∂f(y) ≠ ∅ for |y| < 1, and ∂f = ∅ outside the closed ball.
- On the sphere f = 0, because σ_K(x) ≤ 1 with equality iff x ∈ K (⟨x, z⟩ = 1 with |x| = |z| = 1 forces z = x).
- If x ∈ K_J then ψ := (J + 1)(σ_{K_J} − 1) is convex and finite everywhere, ψ ≤ f, and ψ(x) = 0 = f(x). Any u ∈ ∂ψ(x) is in ∂f(x).
- If |x| = 1 and x ∉ S, put δ_j = 1 − σ_{K_j}(x) > 0. For t ∈ (0, 1/2], positive homogeneity gives (j + 1)(σ_{K_j}((1 − t)x) − 1) = −(j + 1)(t + δ_j − tδ_j) ≤ −(j + 1)(t + δ_j)/2. Fix N and let c_N = min_{j < N} (j + 1) δ_j / 2 > 0. Terms with j < N are at most −c_N; terms with j ≥ N are at most −(j + 1) t/2 ≤ −N t/2. So for t ≤ 2c_N/N the supremum is at most −N t/2, and g((1 − t)x) = −sqrt(2t − t²) ≤ −N t/2 for small t. So f((1 − t)x) ≤ −N t/2 for all small t, for every N. A subgradient u at x would give f((1 − t)x) ≥ f(x) − t⟨u, x⟩ = −t⟨u, x⟩, which is impossible. So ∂f(x) = ∅.

Hence dom ∂f = D ∪ S. ∎ (The factor j + 1 matters: a term with factor 0 would make f ≡ 0.)

**What the answer means.** The obstruction is descriptive-set-theoretic, not geometric: the domain and the range of any maximally monotone operator (in particular any subdifferential) are F_σ, and a convex set need not be F_σ once n ≥ 2. For the ball this is the only obstruction (Theorem 3): a set between the open and the closed ball is a subdifferential domain iff its boundary part is F_σ. Whether every convex F_σ set is a subdifferential domain stays open when the closure has faces (polytopes, cylinders), because the ball construction uses that every boundary point is exposed with its own normal. Question (iii) is not a yes/no question.

**Lean (complete for Theorems 1, 2 and 3).** [lean/SubdiffDomain.lean](lean/SubdiffDomain.lean), Lean 4 + Mathlib v4.36.0, standard axioms only (propext, Classical.choice, Quot.sound). The recession-cone remark is not in Lean.
- `SubdiffDom.main`: for every n ≥ 2 there is a convex set in EuclideanSpace ℝ (Fin n) that is neither the domain nor the range of any maximally monotone operator. Maximal monotonicity is defined by graph inclusion (`MaximalMonotone`). The set is {x₁ > x₀²} ∪ {x₁ = x₀², x₀ irrational} (other coordinates free). This is easier to formalise than the ball with irrational angles; its non-F_σ-ness comes from Baire (`irrational_not_fsigma`).
- `SubdiffDom.main_subdiff`: the same for ∂f, for every f : ℝⁿ → (−∞, +∞] with closed epigraph (written as f : E → ℝ with effective domain D; `subdiff D f`, `epi D f`). The closed graph of ∂f is proved directly (`subdiff_graph_closed`), with no convexity and no Rockafellar theorem.
- `SubdiffDom.ball_characterization`: in any finite-dimensional real inner product space, for S in the unit sphere, S is F_σ iff there is f, convex on the closed ball with closed epigraph, whose subdifferential domain is ball ∪ S. Supporting lemmas: `graph_closed`, `proj_closed`, `dom_fsigma`, `ran_fsigma`, `subgrad_interior` (subgradients at interior points via Hahn–Banach), `sub_at_K`, `no_sub`.

**Earlier claims.** We found no earlier answer. Nam, Thieu and Yen (arXiv 2302.08986, Feb 2023; J. Convex Anal. 2025) say all three questions are unsolved; none of the seven papers citing their journal version is about domains or ranges. Searched: web searches of the questions' wording and of "domain maximally monotone F_σ"; OpenAlex (the 18 papers citing the Math. Program. 2016 version, by title); GitHub issue, code and README searches; indexes of AI-written preprints and results. Bauschke, Moursi and Wang (arXiv 1904.13031) concern ranges in Banach spaces. A review file in blakestone-x/math on GitHub (Dec 2026) cites these questions as related and says its own result leaves general nearly convex sets open.
