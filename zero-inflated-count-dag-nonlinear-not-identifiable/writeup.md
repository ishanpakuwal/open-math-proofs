# Identifiability of nonlinear zero-inflated count DAGs (ZiG-DAGs) needs an extra condition

**AI-assisted proof (Claude)**

**Source.** J. Choi and Y. Ni, "Model-Based Causal Discovery for Zero-Inflated Count Data", JMLR 24 (2023), paper 21-1476 (PMC12337821).
- Definition 2 (nonlinear ZiG-DAG): each node is a zero-inflated generalized hypergeometric (GHPD) count with logit π\_j = Σ\_k f\_jk(X\_k) + μ\_j and h\_j(λ\_j) = Σ\_k g\_jk(X\_k) + ν\_j, where f\_jk and g\_jk are arbitrary (nonlinear) functions, centred: E f\_jk(X\_k) = E g\_jk(X\_k) = 0.
- Theorem 7 states: if the variables are not binary, the graph of a nonlinear ZiG-DAG is identifiable from the joint distribution. With p\_j, q\_j and h\_j fixed, the parameters are identifiable too.

**The paper's wording** (from the PMC author manuscript; subscripts are flattened in that text file and restored here, nothing else changed):
- Model (3): each node has probability generating function G\_j(s; X\_pa(j)) = π\_j(X\_pa(j)) + (1 − π\_j(X\_pa(j))) G(s; a\_j, b\_j, λ\_j(X\_pa(j))), where G is a GHPD generating function. "Particularly, π\_j(·) ∈ (0,1) is the probability that extra zeros occur in addition to the zeros that arise from the GHPD".
- Definition 2: "(Nonlinear ZiG-DAGs) We say a BN B = (G, p) is a nonlinear ZiG-DAG if the joint distribution p factorizes with respect to the DAG G as in (1) with each conditional distribution p(X\_j | X\_pa\_G(j)) having a probability generating function (3), where π\_j(X\_pa\_G(j)) and λ\_j(X\_pa\_G(j)) are given by (5) logit π\_j(X\_pa\_G(j)) = Σ\_{k∈pa\_G(j)} f\_jk(X\_k) + μ\_j, h\_j(λ\_j(X\_pa\_G(j))) = Σ\_{k∈pa\_G(j)} g\_jk(X\_k) + ν\_j, with some strictly increasing functions h\_j and nonlinear functions f\_jk and g\_jk."
- The only standing assumption on f and g: "Without loss of generality, we assume that E f\_jk(X\_k) = E g\_jk(X\_k) = 0, ∀j ∈ V, k ∈ pa\_G(j) because they can always otherwise be absorbed into the intercepts μ\_j and ν\_j."
- Condition 3: "We assume (i) there exists no unmeasured confounder, and (ii) there is no selection bias."
- Theorem 7: "Let B = (G, p) be a nonlinear ZiG-DAG. Assume Condition 3 holds. Then, if the variables are not binary, the graph G is identifiable from the joint distribution p(X). For given (p\_j, q\_j) (which characterizes the generalized hypergeometric function pFq) and given h\_j (the link function for λ\_j), there is a unique set of parameters for the nonlinear ZiG-DAG that induces the observed distribution p(X)."
- Section 4: "While our identifiability theory for nonlinear ZiG-DAGs is general, for structure learning, we need to make specific choice of the nonlinear functions f\_jk and g\_jk." They then use cubic B-splines.
- No smoothness, minimality or faithfulness assumption is made ("Theorems 6 and 7 do not require faithfulness"). The example is faithful anyway: the two variables are dependent.
- *Splines.* The example survives if f must be a cubic spline. On the support {0, 1, 2, …}, the indicator 1{x ≠ 0} equals the cubic spline 1 − ((1 − x)₊)³, which has a single knot at 1. So f\_21 = c·(1 − ((1 − x)₊)³) − const works, and so does f*\_12.

**Result.** Theorem 7 needs an extra condition. If a parent may act on a child through the zero-inflation part alone (f\_jk ≠ 0, g\_jk ≡ 0), identifiability fails already with two nodes. There are two nonlinear zero-inflated Poisson DAGs (log link), X1 → X2 and X2 → X1, with the same joint distribution. Both variables are counts on {0, 1, 2, …}. They are dependent, so faithful. The parameters then cannot be identified either.

If instead every edge must also change the rate (g\_jk non-constant), Theorem B below shows that two-node models with a Poisson child are identifiable, provided the reversed model keeps the parent's family. So for two nodes, "every edge acts on the rate" is exactly the condition that repairs the theorem. Whether it suffices for larger graphs is not settled here.

The linear theorem (Theorem 6) is not affected by this example, and neither is the earlier linear zero-inflated Poisson network of Choi, Chapkin and Ni (NeurIPS 2020).

**Is g ≡ 0 allowed in the paper?** Definition 2 says only "nonlinear functions f\_jk and g\_jk", and does not say whether an edge needs both to be non-zero. The paper's proofs treat an edge as absent only when both parts vanish, which suggests that one non-zero part is enough:
- Proof of Theorem 7 (Appendix D): "it implies that f*\_{k′j}(x\_j) = g*\_{k′j}(x\_j) = 0 for any value of x\_j in its support, and hence k′ ∉ ch*(j)".
- The same proof, for parents: "f\_jl(x\_l+1) = f\_jl(x\_l) and g\_jl(x\_l+1) = g\_jl(x\_l) … we have pa*(j)∖pa(j) = ∅".
- Proof of Theorem 6 (linear): "The finding that α\_jl = β\_jl = 0 for l ∈ pa(j)∖pa*(j) implies that pa(j)∖pa*(j) = ∅".
- Against this, the nonlinear simulations draw both f\_jk and g\_jk from non-constant candidates. The authors' later linear model (DAG0, Choi, Chapkin and Ni, Ann. Appl. Stat. 2025, PMC12395422) requires both parts non-zero on every edge: "with α\_jk, β\_jk ≠ 0 for k ∈ pa(j)".
- So we state the result as a missing condition, not as a flat counterexample to the theorem as the authors may have intended it.

## The example
ZIP(π, λ) puts mass π + (1 − π)e^{−λ} at 0 and (1 − π)·Pois(λ)(x) at x ≥ 1.
- X1 ~ ZIP(1/2, 1).
- X2 given X1: ZIP(π2(1\_{X1≠0}), 2), with π2(0) = 0.3 and π2(1) = 0.5. So f\_21(x) = c·(1{x≠0} − P(X1≠0)), with c = logit 0.5 − logit 0.3, plus an intercept. g\_21 ≡ 0.

The reversed model:
- X2 ~ ZIP(π̄, 2), with π̄ = P(X1=0)·π2(0) + P(X1≠0)·π2(1) = 0.36321…
- X1 given X2: ZIP(π1*(1\_{X2≠0}), 1), with π1*(0) = 0.36840… and π1*(1) = 0.60740… So f*\_12 is an indicator function again, centred, and g*\_12 ≡ 0.

Both are nonlinear ZiG-DAGs in the sense of Definition 2, with the Poisson GHPD and log link. scripts/twonode.py checks, at 50 digits, that the two joint pmfs agree on {0, …, 39}² (max relative difference 1e-50); the equality is exact algebra, see below. P(X2 = 0 | X1 = 0) = 0.3947 and P(X2 = 0 | X1 ≠ 0) = 0.5677, so the variables are dependent.

## Why it works, in general (any GHPD, any link)
Let the parent X1 be zero-inflated with P(X1 = 0) = z1 = π1 + (1 − π1)G1(0), where G1(0) is the GHPD's own zero probability. Let the child depend on X1 only through 1\_{X1≠0}, with conditional pmfs A\_0 and A\_1, both from the same GHPD with the same λ2 and different π2.
- *The child's marginal* is z1·A\_0 + (1 − z1)·A\_1. A zero-inflated pmf is affine in π, so this is again zero-inflated with the same λ2 and π̄ = z1·π2(0) + (1 − z1)·π2(1).
- *X1 given X2 = x.* The mass at a ≥ 1 is proportional to (1 − π1)·GHP(a)·A\_1(x), and the mass at 0 to z1·A\_0(x). This is a zero-inflated law with the same λ1, provided the implied π1*(x) = 1 − (1 − π1)A\_1(x)/M(x) lies in (0,1), where M(x) = z1A\_0(x) + (1 − z1)A\_1(x). It depends on x only through 1\_{x≠0}, because A\_1/A\_0 is constant on x ≥ 1. Then P(X1 = 0 | x) matches automatically, since 1 − z1 = (1 − π1)(1 − G1(0)).
- π1*(x) > 0 exactly when A\_1(x)/A\_0(x) < z1/((1 − π1)G1(0)) = 1 + π1/((1 − π1)G1(0)), at x = 0 and at x ≥ 1. The right side is > 1, so the condition holds on an open set of parameters; for the example it is 3.718, and the two ratios are 1.438 and 0.714.
- So for every GHPD family and every link, there is an open set of non-identifiable nonlinear ZiG-DAGs on two nodes. More nodes can be added as independent nodes, or as common children with the same conditional in both graphs.

## What is true instead: which two-node models reverse (Poisson child)
Take X1 → X2, with X1 any zero-inflated GHPD (parameters π1, λ1, a1, b1) and X2 | X1 zero-inflated Poisson with arbitrary π2(x), λ2(x). (The paper's experiments use Poisson, hyper-Poisson and negative binomial nodes.)

**Theorem B.** The same law is a nonlinear ZiG-DAG X2 → X1, with X1 keeping its GHPD family (a1, b1) and X2 zero-inflated Poisson, if and only if both of the following hold:
- λ2(x) is the same for all x, and π2(x) takes one value at x = 0 and one common value on x ≥ 1. So X2 depends on X1 only through 1{X1 ≠ 0}.
- A\_1(y)/A\_0(y) < 1 + π1/((1 − π1)G1(0)) at y = 0 and at y ≥ 1, where A\_b is the conditional pmf of X2 given 1{X1≠0} = b.

In particular, if X2 really depends on the value of X1 on the positive integers (as in the linear model whenever the slope is nonzero), the direction is identifiable.

*Proof.*
1. *If.* Shown above.
2. *Only if: P(y | x) is geometric in x.* For each y, X1 | X2 = y must be a zero-inflated GHPD with the same a1, b1. Its pmf on x ≥ 1 is proportional to (1 − π1)GHP(x; λ1)·P(y | x), and the GHPD pmf is c(x)λ^x/F(λ). So x ↦ P(y | x) is geometric on x ≥ 1: P(y | x) = K(y)ρ(y)^x, with ρ(y) = λ*(y)/λ1.
3. *Reduce to two constants s and t.* For y ≥ 1, log P(y | x) = D(x) + y·log λ2(x) − log y!, where D = log(1 − π2) − λ2. It must be affine in x on x ≥ 1 for every y. So log λ2(x+1) − log λ2(x) = s and D(x+1) − D(x) = t are constants.
4. *s > 0 is impossible.* Then log(1 − π2(x)) = D(1) + t(x − 1) + λ2(x) grows like e^{sx}, which contradicts log(1 − π2) ≤ 0.
5. *s < 0 is impossible.* Here we use y = 0. We need P(0 | x) = 1 − C·e^{tx}(e^{λ2(x)} − 1) = K0·ρ0^x for all x ≥ 1, with λ2(x) = L·e^{sx}. Expanding, the left side is 1 − Σ\_{k≥1} (C·L^k/k!)·e^{(t+ks)x}. This is an absolutely convergent sum of exponentials in x with distinct rates and nonzero coefficients. Such a sum determines its coefficients from its values at the integers x ≥ 1: divide by the slowest-decaying term, let x → ∞, and repeat. So it cannot equal a single exponential.
6. *s = 0.* Then λ2 is constant on x ≥ 1. Also P(0 | x) = 1 − C′e^{tx} must be a single exponential, which forces t = 0, so π2 is constant on x ≥ 1.
7. *The value at x = 0.* X2 must be zero-inflated Poisson marginally. A mixture of the two conditional pmfs of X2 (given X1 = 0 and given X1 ≥ 1) is of that form only if the two Poisson rates agree, because two Poisson tails with different rates don't add to one. So λ2(0) = λ2(1).
8. *The inequality* is the condition π1*(y) > 0 from above.

For a GHPD child other than Poisson, steps 2 and 3 are unchanged (log P(y | x) has the same form, with F in place of e^λ). Step 5 goes through whenever F has positive Taylor coefficients, and step 4 whenever F grows faster than polynomially or has finite radius. We state Theorem B only for the Poisson child; the same steps appear to cover negative binomial and hyper-Poisson children, but we do not claim them. It also assumes that the reversed model keeps X1's shape parameters (a1, b1). If those may change, step 2 gains a factor c*(x)/c1(x), a ratio of rising factorials, and the argument needs more care. We do not claim that case.

## Where the proof of Theorem 7 breaks
In the proof (Appendix D), take j = X2 and k′ = X1 ∈ ch*(j) ∩ nd(j) ∩ pa(j).
- The proof derives two displayed identities for r and then says "similar to the proof of Theorem 6, we necessarily have … r = 1 as well as f*\_{k′j}(0) = f*\_{k′j}(1), g*\_{k′j}(0) = g*\_{k′j}(1)".
- In the linear case the second identity (for every positive x\_{k′}) forces the slopes α\_{jk′} and β\_{jk′} to vanish, and then the first gives α* = β* = 0.
- In the nonlinear case, an f\_{jk′} that is constant on x ≥ 1 satisfies the second identity with r = 1 while f\_{jk′}(0) ≠ f\_{jk′}(1). In the first identity, the factor coming from f*\_{k′j}(0) ≠ f*\_{k′j}(1) is then cancelled by the factor coming from f\_{jk′}(0) ≠ f\_{jk′}(1).
- The example is exactly this case: both f's are indicator functions, and both g's are 0.
- This is the same slip as in Yu, Drton and Shojaie (CLeaR 2023; our [repo number 288](../zero-inflated-dag-identifiability-fails/writeup.md)): dependence through the indicator of a zero-inflated parent can be reversed by Bayes' rule.

## Lean
lean/ZeroInflatedCountDAG.lean: 275 lines, Lean 4.36 + Mathlib, no sorry, standard axioms only. It proves the refutation of Theorem 7 in full.
- `TwoNode`: a two-node nonlinear zero-inflated Poisson DAG. The root is ZIP(p, l), and the child given root value x is ZIP(q x, m x), with arbitrary q : ℕ → (0,1) and m : ℕ → (0,∞). These are exactly Definition 2's models with the Poisson GHPD and log link: logit q = f + μ and log m = g + ν, with f and g arbitrary. The centring E f = E g = 0 only moves constants into μ and ν.
- `TwoNode.hasSum`: every such model is a probability distribution on ℕ × ℕ.
- `G` and `G'`: the example, one model in each direction. All parameters lie in their ranges (`πbar_mem`, `πs_pos`, `πs_lt`). `πs_ind` shows that the reversed zero-inflation depends on X2 only through 1{X2 ≠ 0}.
- `joint_eq`: G.pmf a b = G'.pmf b a for all a, b ∈ ℕ.
- `G_dep`, `G'_dep`: in each model the child's law really depends on the parent.
- `not_identifiable`: bundles the above.
- General mechanism, for any base count law B (GHPDs included):
  - `gen_joint_eq`: the exact refactorisation X2 ~ zi(π̄, B2), X1 | X2 = y ~ zi(π*(y), B1).
  - `gen_pistar_pos`: π*(y) > 0 iff A1(y)·(1 − p1)·B1(0) < z1·A0(y).
- Theorem B (the "only if" direction of the two-node characterisation) is by hand, not in Lean.

## Checks and earlier claims
- scripts/twonode.py (mpmath, 50 digits): joint equality, π* values, dependence, and the general inequality.
- Earlier claims (2 Jan 2027):
  - All 13 OpenAlex citers listed. Sources read where relevant: 2611.11448 (ZIO, assumes ZIPBN identifiable, linear only), 2512.16233, 2610.23543, 2609.06098, 2603.25838, 2508.00993, 2611.33225; none questions Theorem 7.
  - GitHub issue, code and README searches ("ZiG-DAG", "zero-inflated" identifiability) found only the authors' package junsoukchoi/ZiGDAG.
  - He index: no hit. OpenAlex title search: no hit. DataCite: no hit. WebSearch: no hit.
- The authors' AOAS 2025 follow-up (DAG0, PMC12395422) was read. It is linear, zero-inflated negative binomial, and requires α\_jk, β\_jk ≠ 0, so it is not affected.
