# Zero-inflated Hurdle DAG models are not identifiable within a Markov equivalence class without strong polynomials

**AI-assisted proof (Claude)**

**Source.** S. Yu, M. Drton, A. Shojaie, "Directed Graphical Models and Causal Discovery for Zero-Inflated Data", CLeaR 2023, PMLR 213 (arXiv 2004.04150, v1).
- Theorem 10 states: if a density with Hurdle-polynomial node conditionals is Markov and faithful w.r.t. two distinct Markov-equivalent DAGs G, G', and hypotheses (i) or (ii) hold for the reversed pair, then the density is of two-Gaussian type.
- Corollary 11 concludes that DAGs with at most 3 nodes are identifiable.
- The paper conjectures that for m > 3 the two-Gaussian sets are empty, which would give full identifiability.

**Result.** Theorem 10 and the identifiability claim of Corollary 11 are false, already for m = 3. For every m ≥ 3 there is a density that is Markov and faithful w.r.t. two distinct Markov-equivalent DAGs, with Hurdle-polynomial conditionals meeting the hypotheses, and it is not of two-Gaussian type. So the conjectured identifiability for m > 3 fails too. Theorem 6 (identifiability when every log-odds polynomial is a strong Hurdle polynomial) is not affected, and neither is the paper's estimation method used under that assumption. In the example, the log-odds of t does not depend on its parent's value, so it is not strong.

## The example (m = 3)
G: z → t → s. G': s → t → z. All Gaussians have variance 1; φ\_m is the N(m,1) density and σ the logistic function.
- Root (z in G, s in G'): 0 with probability 1/2, otherwise N(0,1).
- Middle t given its parent y: 0 with probability 1/2; otherwise N(1\_y, 1), so the mean is 1 if y ≠ 0 and 0 if y = 0.
- Leaf (s in G, z in G') given t: nonzero with log-odds (t − 1/2)·1\_t; if nonzero, N(0,1).

In the moment parametrisation these are Hurdle polynomials: logit p\_t = 0 and μ\_t = 1\_y; logit p\_leaf = t·1\_t − (1/2)·1\_t and μ\_leaf = 0.

**Equal joints.** Write a = 1\_z and b = 1\_s.
- If t = 0, both factorisations equal root(z)·(1/2)·root(s).
- If t ≠ 0, the common factors cancel, and equality reduces to φ\_a(t)·σ\_b = φ\_b(t)·σ\_a, with σ\_1 = σ(t − 1/2) and σ\_0 = 1 − σ(t − 1/2). This is trivial when a = b. When a = 1 and b = 0 it reads φ\_1(t)/φ\_0(t) = e^{t − 1/2} = σ(t − 1/2)/(1 − σ(t − 1/2)), which holds. The case a = 0, b = 1 is the same.

**Hypotheses of Theorem 10.** The Proposition-8 triples are (z, t, ∅) and (t, s, ∅).
- Node t in G: β\_t = μ\_t depends on 1\_z, so (i) holds.
- Node z in G': α\_z = logit p\_z − log sqrt(2π) = (t − 1/2)·1\_t − log sqrt(2π) depends on the value of t, so (ii) holds.
- The triple (t, s, ∅) is symmetric.

**Not two-Gaussian.** Given z ≠ 0, z is N(0,1), a single Gaussian.

**Faithfulness (every m, including the extension below).** Given t, all leaves (z included, and the extra x\_i) are independent, and each is nonzero with the same probability g(t), where g(0) = 1/2 and g(t) = σ(t − 1/2) for t ≠ 0. The independences implied by the star around t are exactly "leaves independent given any set containing t". Every other one fails:
- *Two leaves l, l' given values of some other leaves C (t not in C).* The law of t given C is the prior times a positive likelihood, so it keeps an atom at 0 and a positive density on R. Hence g(t) is not a.s. constant given C, and Cov(1\_{l≠0}, 1\_{l'≠0} | C) = Var(g(t) | C) > 0.
- *t and a leaf l given C.* P(l ≠ 0 | t, C) = g(t) is not constant on the support of t given C.

Numerically, P(s ≠ 0 | z = 0) = 0.44899 while P(s ≠ 0 | z ≠ 0) = 0.55101.

## Every m ≥ 3
Add nodes x\_1, …, x\_{m−3} as children of t in both graphs, each with the leaf's conditional.
- The graphs have the same skeleton and no v-structures, so they are Markov equivalent.
- The extra factors are shared, so the joints stay equal.
- Faithfulness: by the argument above; also checked through exact indicator tables for m = 4, 5 (scripts/faith.py; smallest cross-ratio gap 8.4e-4).

## Where the proof of Theorem 10 breaks
- The proof says that, "by discussion above", both β2 (of node 2 given node 1 in G) and β1′ (of node 1 given node 2 in G') are nonconstant. Under hypothesis (ii), that need not hold.
- Its last step then treats "β1′ is an absolute constant and α2 depends on y1 only through 1\_{y1}" as contradicting the assumptions. It does not: node 2 satisfies (i) through the 1\_{y1}-term of β2, and node 1 satisfies (ii).
- The example is exactly this case: β1′ = 0, α2 = −1\_z/2 + const, β2 = 1\_z.
- In the example, Bayes' rule turns "mean depends on the neighbour's indicator" into "log-odds linear in the neighbour's value".

## Further result (by hand): the two-Gaussian sets are empty for a suitable triple
For every m, and every pair of distinct Markov-equivalent DAGs G, G', there is a Proposition-8 triple for which no distribution in the Hurdle-polynomial model of G' is of two-Gaussian type. So the literal emptiness statement holds for a suitable triple. The example above shows that this does not give identifiability, because Theorem 10 fails.

### Lemma A (analytic)
Let p factor over a DAG H with Hurdle conditionals whose canonical parameters α\_v, β\_v are polynomials in the parents' values and indicators (the moment form gives such α, β too). Let V be a node, P a set of other nodes, A = An\_H({V} ∪ P) and R = A \ ({V} ∪ P). If V is d-separated from R by P in H, then for almost every y\_P the density of Y\_V given Y\_V ≠ 0, Y\_P = y\_P is not a mixture c1 φ1 + c2 φ2 (c1, c2 > 0) of two distinct Gaussians.

*Proof.* A is ancestral, so p(y\_A) = ∏\_{v∈A} f\_v. By d-separation, p(y\_V | y\_P) = p(y\_V | y\_P, y\_R). Also by d-separation no parent or child of V lies in R. So, as a function of y\_V ≠ 0 (where 1\_{y\_V} = 1), this is proportional to f\_V(y\_V | pa) ∏\_{c ∈ ch(V) ∩ P} f\_c, which equals exp(Q(y\_V)) / ∏\_c Z\_c(y\_V). Here Q is a real polynomial and Z\_c = 1 + sqrt(2π/k\_c) exp(s\_c), with s\_c = α\_c + β\_c²/(2k\_c) a polynomial in y\_V. Suppose this equals a two-Gaussian mixture on R \ {0}. Both sides extend meromorphically to C, and the mixture is entire. The numerator never vanishes and each Z\_c is entire, so no Z\_c may vanish on C. A nonconstant polynomial s\_c is onto C, so Z\_c would vanish somewhere. Hence every s\_c is constant, and the density is ∝ exp(Q). If deg Q ≠ 2, exp(Q) cannot match the Gaussian tails. If deg Q = 2, exp(Q) = c1 e^{r1} + c2 e^{r2} with r1 ≠ r2 quadratics contradicts the linear independence of exponentials of distinct polynomials (c1, c2 > 0). ∎

### Lemma B (graph)
Let G ≠ G' be Markov equivalent. Remove, one at a time, nodes that are sinks in both graphs with the same parents. This changes no remaining parent set, no ancestral set of remaining nodes and no d-separation among them, and it stops with two distinct graphs. Let s be a sink of the reduced G, with N = pa\_G(s) = all neighbours of s. Then s is not a sink of G', so it has G'-children; let t be the last of them in a topological order of G'. Put P = N \ {t}. Then:

1. (t, s, P) is a Proposition-8 triple.
   - t→s is in G and s→t is in G', and pa\_G(s) \ {t} = P.
   - Every a ∈ P is adjacent to t. Otherwise a→s←t would be a v-structure of G, but it is not one in G'.
   - Every a ∈ P satisfies a→t in G'. If a ∈ pa\_G'(s), this follows from acyclicity. If a is a G'-child of s, it follows from the choice of t.
   - Any other G'-parent z of t would be non-adjacent to s. Then z→t←s would be a v-structure of G', but G has t→s. So pa\_G'(t) \ {s} = P.
2. s is d-separated from R = An\_G'(P ∪ {s}) \ (P ∪ {s}) by P in G'.
   - t is not in An\_G'(P ∪ {s}) (by acyclicity and a→t above). So every G'-neighbour of s inside this ancestral set lies in P.
   - A path from s starts at some p ∈ P. If p is a non-collider on the path, the path is blocked, since p is conditioned on.
   - If p is a collider, s→p←q, then q is adjacent to s. Otherwise the v-structure s→p←q of G' would be absent in G, where s is a sink. So q ∈ P, and q is a non-collider on the path, so the path is blocked.

Applying Lemma A in G' with V = s and the triple of Lemma B shows that Y\_s given Y\_s ≠ 0 and Y\_P is not a two-component mixture. The rule of Lemma B was also checked exhaustively on all ordered pairs of distinct Markov-equivalent DAGs on 3, 4 and 5 labelled nodes (54; 2,424; 204,400 pairs; scripts/rule.py, mec.py, mec3.py; run `python3 rule.py 4` and `python3 mec3.py 4` from the scripts folder).

## Exactly when does reversal fail? Chains and trees (by hand)
Setting: the paper's Hurdle model. Each node has log p(y | pa) = α(pa)·1\_y + β(pa)·y − y²/(2v) − log Z(pa), where α and β are Hurdle polynomials in the parents' values and indicators and the variance v is a fixed constant of the node. So P(y ≠ 0 | pa) ∈ (0,1), and given y ≠ 0 the node is N(β(pa)·v, v). Call the law of a node given that it is nonzero its *value law*.

**Theorem C (chains).** Let p be a Hurdle law Markov to the chain G: x₀ → x₁ → … → x\_k. Then p is also a Hurdle law Markov to the reversed chain G': x\_k → … → x₀ if and only if every edge x → y is of one of two types, and the types follow the rule below.
- *Indicator edge:* α\_y and β\_y depend on x only through 1\_x. Write μ\_a = β\_y(a)·v\_y for a = 0, 1.
- *Posterior edge:* β\_y does not depend on x, and for x ≠ 0, logit P(y ≠ 0 | x) = ε·log(w₁φ₁(x) / (w₀φ₀(x))) with ε = ±1. Here the value law of x is w₀φ₀ + w₁φ₁ (normalised), a mixture of two Gaussians with the same variance, as explained below. P(y ≠ 0 | x = 0) is free.

Rule: call a node *single* if its value law (marginal under p) is one Gaussian, and *double* if it is a mixture of two Gaussians with distinct means. x₀ is single.
- The edge out of a single node must be an indicator edge. The child is single if μ₀ = μ₁, and double if μ₀ ≠ μ₁; then its value law is w₀φ₀ + w₁φ₁ with w\_a = P(1\_x = a)·P(y ≠ 0 | 1\_x = a) and φ\_a = N(μ\_a, v\_y).
- The edge out of a double node must be a posterior edge. The child is then single.
- x\_k must be single.

So the chains whose law fits both directions are exactly the ones built from indicator links and "mean switch, then posterior" pairs. The example above is the 3-node case single → double → single, with ε = 1.

*Proof sketch.* Under G the reversed conditionals are p(x\_i | x\_{i+1}) ∝ p(x\_i)·p(x\_{i+1} | x\_i), where p(x\_i) is the G-marginal. p is a Hurdle law for G' exactly when x\_k has root form and each of these conditionals has Hurdle form with a fixed variance. Go along the chain.
1. *Out of a single node x (value law N(m, v\_x)).* Take x\_{i+1} = y = 0. Then log p(x | y = 0) = log p(x) − log Z\_y(x) must be quadratic in x, so log Z\_y(x) = log(1 + c·e^{q(x)}) is a polynomial, with q = α\_y + β\_y²v\_y/2. A nonconstant polynomial q makes that impossible. Along some ray, q → −∞ or q → +∞. If q → −∞, the polynomial log Z\_y tends to 0 along the ray without being 0. If q → +∞, the polynomial log Z\_y − q − log c = log(1 + e^{−q}/c) does the same. Both are impossible, since a polynomial that tends to 0 along a ray is 0. So q is constant. For y ≠ 0, the part of log p(x | y) that depends on x changes by α\_y(x) + β\_y(x)·y between y = 0 and y. This must be affine in x for every y, because the x² coefficient is fixed at −1/(2v\_x). So α\_y and β\_y are affine in x. Then q constant forces both slopes to be 0: the x² term gives the slope of β, and then the x term gives the slope of α. So the edge is an indicator edge. Conversely, an indicator edge gives logit P(x ≠ 0 | y) = const + log(P(y | 1\_x = 1)/P(y | 1\_x = 0)), which is affine in y for y ≠ 0 because the two Gaussians share v\_y. The value law of x given y is unchanged. So the reversed conditional is Hurdle.
2. *Out of a double node x (value law ∝ w₀φ₀ + w₁φ₁, μ₀ ≠ μ₁, w₀, w₁ > 0).* For y = 0 and for y ≠ 0, the function (w₀φ₀ + w₁φ₁)(x)·P(y | x) must be a Gaussian in x with the node's fixed variance v\_x.
   - At y = 0 this reads (w₀φ₀ + w₁φ₁)/Z\_y = c·(Gaussian). Letting x → ±∞ forces the Gaussian to be φ\_c for one c ∈ {0, 1}, and then 1/Z\_y = w\_cφ\_c/(w₀φ₀ + w₁φ₁). Adding the y ≠ 0 mass gives the posterior formula with ε = ±1.
   - At y ≠ 0 we get w\_{c'}φ\_{c'}(x)·N(y; β\_y(x)v\_y, v\_y). Its x² coefficient is −1/(2v\_x) − v\_y·(slope of β\_y)²/2, and β\_y has degree at most 1. So β\_y is constant.
   - Then y's value law is one Gaussian, so y is single. Conversely, a posterior edge gives x | y = 0 ∝ φ\_c and x | y ≠ 0 ∝ φ\_{c'}, both Hurdle. P(x ≠ 0 | y) depends only on 1\_y.
3. *x\_k.* It is a root in G', so its value law must be one Gaussian. A double node is a genuine two-component mixture, and two-component Gaussian mixtures are identifiable, so it fails.

For a node x that is not single, step 1's argument shows the edge can't be an indicator edge. Then (w₀φ₀ + w₁φ₁)·f(1\_x) stays a two-component mixture, which is not a Gaussian. Nodes with more than two components never arise, because every child of a single node is single or double.

**Checks.**
- chainfam.py: 60-digit check that the two joint densities of the 3-node family agree, for both signs ε and 20 random parameter sets (max relative difference 9e-46).
- chain5.py: a 5-node chain single → double → single → double → single, computed numerically. Each reversed conditional has an exactly quadratic log-density with the right leading coefficient (cubic and quartic fit terms at 1e-14 or below), and the leaf's value law is one Gaussian.

**Trees.** Markov-equivalent trees differ only in the root, and G' reverses exactly the path between the two roots. Every other edge keeps its direction and its conditional, and the marginal of a path node involves only the path before it. So Theorem C applies verbatim to that path, and nothing is required off the path.

**Faithfulness in the 3-node family.** Take z → t → s, single → double → single.
- Four independences always fail:
  - z ⊥ t and z ⊥ t | s: P(z ≠ 0 | t) has logit affine in t with slope (μ₁ − μ₀)/v\_t ≠ 0.
  - t ⊥ s and t ⊥ s | z: P(s ≠ 0 | t) is the posterior, which is not constant.
- z ⊥ s holds exactly when Cov(P(z ≠ 0 | t), P(s ≠ 0 | t)) = 0. This is an affine equation in the free value P(s ≠ 0 | t = 0), so it picks out at most one value of that parameter.
- So the family is faithful off a codimension-one set.
- The same reasoning shows the example above is not an isolated accident: every law of this shape breaks Theorem 10.

**What is not covered.** General Markov-equivalent pairs, which are linked by sequences of covered-edge reversals with parents. Each reversal adds polynomial conditions in the common parents, so no equally clean statement is claimed there.

## Lean
lean/ZeroInflatedChain.lean (1,003 lines, Lean 4.36 + Mathlib, standard axioms only, no sorry) proves the m = 3 claim in full: the two laws are equal, and faithfulness is proved for the law itself, as statements about its measures of events.

Equal laws:
- `ZI.joint_eq`: the two factorisations agree at every point, zero cases included.
- `law_eq`: the two laws, as measures with these densities on (δ₀ + Lebesgue)³, are equal.
- `joint_eq_leaves`: the same with any number of extra leaves.

The model:
- `root_normalised`, `mid_normalised`, `leaf_normalised`: each conditional has mass 1.
- `probs_valid`: the hurdle probabilities lie in (0,1).
- `leaf_logit`, `mid_form`: the Hurdle-polynomial form.
- `hyp_i`, `hyp_ii`: hypotheses (i) and (ii) of Theorem 10.

Not of two-Gaussian type:
- `root_nonzero`, `not_two_gaussian`: given z ≠ 0, z is N(0,1), and N(0,1) is not a positive mixture of two distinct Gaussians.

Faithfulness for m = 3:
- `cond_indep_z_s_given_t`: z ⊥ s | t holds, because the density factorises.
- All five other independences fail:
  - `marginal_dependence`: z and s.
  - `dep_z_t`: z and t.
  - `dep_t_s`: t and s.
  - `dep_z_t_given_s`: z and t given s = 0.
  - `dep_t_s_given_z`: t and s given z = 0.
- These are strict inequalities between integrals over t, comparing T = (1,2) with T = (3,4).
- `lawG_univ`: the law `lawG` (density on (δ₀ + Lebesgue)³) is a probability measure.
- `lawG_box`, `box_factor`: the law of a box A × T × C is the iterated integral of the density over it (Tonelli, twice). The z-, t- and s-integrals are then computed for the events {z = 0}, {z ≠ 0}, t ∈ (a, b) with a > 0, t anywhere, {s = 0}, {s ≠ 0}, s anywhere. For example P(1\_z = a, t ∈ T, s ≠ 0) = (1/4) ∫\_T φ\_a σ(t − 1/2).
- The five failures, stated for the law: in each, the law's measures of four events violate the product rule that the independence would force (P(E₁)P(E₂) = P(E₃)P(E₄)):
  - `law_dep_z_s`: P(z≠0, s≠0)·P(z=0) ≠ P(z=0, s≠0)·P(z≠0).
  - `law_dep_z_t`: P(z≠0, t∈(1,2))·P(z=0, t∈(3,4)) ≠ P(z≠0, t∈(3,4))·P(z=0, t∈(1,2)).
  - `law_dep_t_s`: P(t∈(1,2), s≠0)·P(t∈(3,4)) ≠ P(t∈(3,4), s≠0)·P(t∈(1,2)).
  - `law_dep_z_t_given_s`: as `law_dep_z_t`, each event intersected with {s = 0}.
  - `law_dep_t_s_given_z`: as `law_dep_t_s`, each event intersected with {z = 0}.

Faithfulness for general m is by hand (the covariance argument above).

## Checks and files
The scripts are in `scripts/`.
- chainfam.py, chain5.py: checks for Theorem C (see above).
- chk.py: independent mpmath check of the joints and normalisations, and of P(s ≠ 0 | z) (max relative difference 3e-28).
- chain3\_check.py: a second independent check.
- rule.py, mec.py, mec3.py: exhaustive graph checks for the further result.
- faith.py: leaf–leaf dependence for m = 4, 5.

## Earlier claims
None found. Searched:
- OpenAlex citers of both records (10);
- the text of 2406.00549, 2403.15500, 2512.16233 and 2610.23543;
- web search for an erratum or counterexample;
- GitHub issue, README and code searches (title, "two-Gaussian type").

Unread: S. Yu, PhD thesis, University of Washington, 2020 ("Non-Gaussian Graphical Models: Estimation with Score Matching and Causal Discovery under Zero-Inflation").
