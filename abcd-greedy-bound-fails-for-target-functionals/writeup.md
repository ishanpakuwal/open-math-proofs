# The greedy (1 − 1/e) guarantee of the ABCD-Strategy does not extend to arbitrary target functionals

**AI-assisted proof (Claude)**

## The question

R. Agrawal, C. Squires, K. Yang, K. Shanmugam, C. Uhler, "ABCD-Strategy: Budgeted Experimental Design for Targeted Causal Structure Discovery", AISTATS 2019 (PMLR 89), arXiv 1902.10347.

Theorem 4.1, verbatim (arXiv source):

> "Suppose f(G) = G i.e. the goal is to recover the full graph as in [...]. Then the difference between the global optimum
> v\*\_b = max\_{ξ ∈ ℤ^{I\*} ∩ C\_{N,b}} E\_{G | D\_{b−1}} E\_{y | G, θ̂\_MLE, ξ} Ũ^f\_{M.I.}(y, ξ; D)
> and ṽ\_b = GreedyDesign(Ũ^f\_{M.I.}, N\_b, I\*), the output of Algorithm 2 in batch b, satisfies ṽ\_b ≥ (1 − 1/e) v\*\_b, where C\_{N,b} is defined as in Eq. (4)."

The remark that follows, verbatim:

> "We conjecture that Theorem 4.1 holds for arbitrary functions f, but we currently only have a proof (see Appendix) for the case when f(G) = G."

## Result

**Theorem.** The conjecture is false, and no constant factor holds for general f: for every c > 0 there is an instance in the paper's setting (linear Gaussian SEM, single-node interventions, batch budget N\_b = 2, target f a function of G) where GreedyDesign returns a batch of value less than c · v\*\_b.

## The paper's setting, checked item by item

- **Model.** A linear causal model on a DAG G with edge weights θ (Section 2); data Gaussian; θ̂\_MLE is the per-DAG MLE from the data D collected so far (Section 4.2).
- **Posterior.** The objective uses P̃(G | D) ∝ P(D | G, θ̂\_MLE) P(G) (their Eq. (13)), where P(G) is a prior over DAGs. Definition 3.1 and Eq. (13) place no restriction on P(G); a uniform prior is assumed only in Proposition 3.2, not in Theorem 4.1. We take P(G) supported on one Markov equivalence class (MEC). Gaussian maximum likelihood is score-equivalent, so P(D | G, θ̂\_MLE) is the same for all DAGs in the MEC and P̃(G | D) = P(G) on it. (Equivalently: take b = 1 with D observational only.)
- **Objective.** Ũ^f\_{M.I.} averaged over G and y is the mutual information I(f(G); Y\_ξ) under P̃ (the first display in their proof of Lemma A.2 writes it as H − H(· | Y\_ξ)).
- **Designs.** ξ ∈ ℤ^{I\*} ∩ C\_{N,b}: a multiset of |ξ| = N\_b interventions from I\*, one sample each; repeats allowed (Eq. (4)).
- **Greedy.** Algorithm 2 adds, N\_b times, some I ∈ argmax\_{I ∈ I\*} U(ξ ∪ I). Ties may be broken arbitrarily; below there are no ties at the first step, and the bound at the second step holds for every choice.

## The instance

Six variables A, B, C, D, E, F. The essential graph is three disjoint undirected edges A–B, C–D, E–F, so the MEC has 8 DAGs, indexed by orientations o\_AB, o\_CD, o\_EF ∈ {0, 1} (1 means the intervened node in I\* below is the tail).

- **Data and MLE.** Let D be observational data whose sample moments are: mean 0; for each pair (A, B), (C, D), (E, F): variance 1 at A, C, E, variance 2 at B, D, F, covariance 1 within the pair, 0 across pairs. Then the MLE is: for X → Y, weight 1, Var(X) = 1, residual variance 1; for Y → X, Var(Y) = 2, weight 1/2, residual variance 1/2.
- **Interventions.** I\* = {do(A = 6), do(C = 6), do(E = 6)}. Under θ̂\_MLE, a sample of do(A = 6) has B ~ N(6, 1) if o\_AB = 1 and B ~ N(0, 2) if o\_AB = 0. The other four variables have the same law in all 8 DAGs (the pairs are independent and each pair's observational law is orientation-free). So the sample depends on G only through o\_AB, and likewise for do(C) (through o\_CD) and do(E) (through o\_EF).
- **Prior on the MEC.** Fix ε ∈ (0, 1/2). o\_AB and o\_CD are i.i.d. uniform, f := 1{o\_AB = o\_CD}, and P(o\_EF = f | o\_AB, o\_CD) = 1/2 + ε.
- **Target.** f(G) = 1{o\_AB = o\_CD}: "A–B and C–D are oriented the same way relative to A and C". It is a function of G.

## Proof

Write Y\_I for one sample of intervention I, and p\_1, p\_0 for the laws N(6, 1), N(0, 2).

**Step 1 (exact independence).** P(o\_AB = a, f = v, o\_EF = e) = (1/4) q(e | v), where q(e | v) = 1/2 + ε if e = v and 1/2 − ε otherwise, because for each a exactly one value of o\_CD gives f = v. Hence o\_AB is independent of the pair (f, o\_EF), and in particular of f. The same holds for o\_CD.

**Step 2 (first greedy step).** Y\_{do(A)} depends on G only through o\_AB, which is independent of f, so I(f; Y\_{do(A)}) = 0; likewise I(f; Y\_{do(C)}) = 0. For do(E), the law of Y\_{do(E)} given f = v is (1/2 + ε) p\_v + (1/2 − ε) p\_{1−v}; the two laws differ by 2ε(p\_1 − p\_0) ≠ 0, so I(f; Y\_{do(E)}) > 0. Greedy picks do(E), with no tie.

**Step 3 (second greedy step).** Whatever greedy adds, the batch is {do(E), I} with I ∈ I\*. Its data depend on G only through (o\_EF, o\_X) for X ∈ {AB, CD} or through o\_EF alone, plus noise independent of G. By data processing, I(f; Y\_ξ) ≤ I(f; (o\_EF, o\_X)) = I(f; o\_EF) + I(f; o\_X | o\_EF) = I(f; o\_EF), since o\_X is independent of (f, o\_EF) (Step 1). And I(f; o\_EF) = log 2 − h(1/2 + ε), where h is the binary entropy in nats. So

  ṽ\_b ≤ log 2 − h(1/2 + ε),

which tends to 0 as ε → 0.

**Step 4 (optimum bounded below independently of ε).** The batch {do(A), do(C)} is feasible. Its data (Y\_B, Y\_D) depend only on (o\_AB, o\_CD), whose law (uniform on {0,1}²) does not involve ε, and f is a function of (o\_AB, o\_CD). So K := I(f; Y\_{do(A)}, Y\_{do(C)}) does not depend on ε. It is positive: given f = 1, (Y\_B, Y\_D) has law (1/2)(p\_1⊗p\_1 + p\_0⊗p\_0); given f = 0, (1/2)(p\_1⊗p\_0 + p\_0⊗p\_1). For the event E\_t = {Y\_B > t, Y\_D > t}, with r\_i = p\_i(Y > t),

  P(E\_t | f = 1) − P(E\_t | f = 0) = (r\_1 − r\_0)²/2 > 0

whenever r\_1 ≠ r\_0; at t = 3, r\_1 = Φ(3) and r\_0 = 1 − Φ(3/√2), which differ. Two conditional laws of the data differ, so K > 0.

**Conclusion.** v\*\_b ≥ K > 0 for every ε, and ṽ\_b ≤ log 2 − h(1/2 + ε). Given c > 0, choose ε ∈ (0, 1/2) with log 2 − h(1/2 + ε) < cK. Then ṽ\_b < c · v\*\_b. ∎

For illustration, at ε = 0.1 numerical integration (scripts/xor.py) gives first-step gains 0, 0, 0.0285 bits, greedy batch values 0.0290 (E, E) and 0.0285 (E, A), optimum 0.9487 bits: a ratio of 0.031. The proof does not use these numbers.

## Why it fails

For f(G) = G the objective I((G, θ̂); Y\_ξ) is DR-submodular in ξ because samples are conditionally independent given G (their Lemma A.2). For a coarser target f the samples are no longer conditionally independent given f, and the gains can be complementary: each of do(A), do(C) alone says nothing about a parity of two orientations, while together they determine it. This is the standard XOR obstruction to submodularity of information about a function of the hypothesis. So the conjecture needs a restriction on f (for instance, f whose level sets make the samples conditionally independent given f).

## Lean

lean/ABCDGreedy.lean (Lean 4 + Mathlib; no sorry; axioms propext, Classical.choice, Quot.sound). It defines the law and the mutual information of finite random variables and proves, for the prior above on the 8 orientations:

- `mi_indep`: if Z is independent of (X, Y), then I(X; (Y, Z)) = I(X; Y) (general finite lemma);
- `indep_AB`, `first_step_AB`, `first_step_CD`: the independence in Step 1, and I(f; o\_AB) = I(f; o\_CD) = 0;
- `greedy_pair`: I(f; (o\_EF, o\_AB)) = I(f; o\_EF);
- `mi_EF`, `mi_EF_pos`: I(f; o\_EF) = log 2 − h(1/2 + ε) > 0;
- `small_ratio`: for every c, K > 0 some ε ∈ (0, 1/2) makes 0 < log 2 − h(1/2 + ε) < cK;
- `law_ABCD_indep_eps`, `event_gap`: the law of (o\_AB, o\_CD) does not depend on ε, and the event-probability gap (r\_1 − r\_0)²/2 is positive.

**Lean: Not complete.** Not in Lean: the Gaussian samples and the MLE computation, data processing from orientations to continuous samples, positivity of mutual information from differing conditional laws, and the reading of the paper's objective as I(f; Y\_ξ).

## Earlier claims

No counterexample to this remark found. Searched: GitHub code, issue and README searches for the arXiv id, "ABCD-Strategy", and "submodular" with "experimental design", "target functional" and the authors' names; OpenAlex title search; DataCite; the He index. Related but different: Sussex, Uhler, Krause (arXiv 2105.14024) show non-submodularity for a different objective over a bag of DAGs and suspect submodularity for the full MEC; D'Ambrosio (Zenodo 21972344, 2026) studies a compelled-edge reward; TorchOED's L13 audit (GitHub, Dec 2026) mentions non-submodularity of a total-effect Bayes risk on a known DAG. Tigas et al. (arXiv 2203.02016) cite submodularity of mutual information for f = G.
