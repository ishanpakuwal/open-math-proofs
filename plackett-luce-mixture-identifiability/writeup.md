# Mixtures of k Plackett–Luce models are identifiable exactly when there are at least 2k alternatives

**AI-assisted proof (Claude)**

**Lean status:** complete for the theorem: linear independence, the conjecture with the paper's definition of identifiability, and the exact condition 2k ≤ m. The remark on partial orders is not in Lean.

## Statement
In a Plackett–Luce model over m alternatives with weights θ\_1, …, θ\_m > 0 (sum 1), a ranking is drawn one place at a time. Each remaining alternative is picked with probability proportional to its weight. A k-mixture first picks one of k such models, with positive probabilities, and then draws a ranking from it. The mixture is *identifiable* if two different mixtures with at most k components never give the same distribution over all m! rankings.

Zhao, Piech and Xia (ICML 2016, arXiv 1603.07323) proved that k-mixtures are not identifiable when m ≤ 2k − 1, and that 2-mixtures are identifiable when m ≥ 4. They conjectured that m ≥ 2k is enough for every k.

**Theorem.** Any at most m different Plackett–Luce distributions over m alternatives are linearly independent. Hence k-mixtures are identifiable when m ≥ 2k, and for m ≥ 2 this holds exactly when m ≥ 2k.

So the conjecture is true.

## Proof
Write P\_x for the distribution with weights x, on the set s of m items. The proof is by induction on m. For m = 1 there is only one parameter. Let m ≥ 2 and suppose Σ\_{x∈Q} c\_x P\_x = 0, where Q is a nonempty set of at most m different parameters and every c\_x ≠ 0. One parameter alone is impossible because P\_x > 0, so |Q| ≥ 2. For an item i, let π\_i x be the weights of the other items, rescaled to sum 1.

**Two relations.** Fix an item i. Rankings with i first give Σ c\_x x\_i P\_{π\_i x} = 0 on s∖{i}. Summing over all places of i gives Σ c\_x P\_{π\_i x} = 0, since forgetting i leaves a Plackett–Luce model. So Σ c\_x (x\_i − t) P\_{π\_i x} = 0 for every number t.

**Dichotomy.** Fix r ∈ Q. For each item i, one of these holds:
- (a) x\_i = r\_i for all x ∈ Q, or
- (b) some other x ∈ Q has π\_i x = π\_i r. Call x a partner of r for i.

Suppose (b) fails. If π\_i takes at most m − 1 values on Q, induction applies to the grouped relations. The group of r is {r} alone, so t = 0 and t = 1 give c\_r r\_i = 0 and c\_r (r\_i − 1) = 0, hence c\_r = 0, a contradiction. Otherwise |Q| = m and π\_i is injective on Q. Take t = r\_i. The term of r drops out, m − 1 different distributions remain, and induction gives c\_x (x\_i − r\_i) = 0 for all x. This is (a).

**Every item has a partner.** Since |Q| ≥ 2, some item i is not constant on Q, so r has a partner x for i. Then x\_i ≠ r\_i, and all other weights are scaled by the factor (1 − x\_i)/(1 − r\_i) ≠ 1. So x and r differ in every coordinate. Therefore (a) fails for every item, and r has a partner for every item.

**Counting.** Let m ≥ 3. If x is a partner of r for both i and j, take a third item a. Then x\_a/r\_a = x\_j/r\_j from the first relation, and x\_a/r\_a = (1 − x\_j)/(1 − r\_j) from the second. So x\_j = r\_j, which was excluded. Hence the partners for the m items are m different elements of Q∖{r}, and |Q| ≥ m + 1, a contradiction. For m = 2 we have Q = {r, x} with x\_i ≠ r\_i, and the relation with t = x\_i gives c\_r (r\_i − x\_i) = 0, a contradiction. ∎

**From independence to identifiability.** Two mixtures with at most k components involve at most 2k ≤ m different parameters. Their difference is a linear relation, so all weights agree. This also covers mixtures that share components.

**The other direction** is Theorem 1 of the paper. Give one item weight u and the others weight 1. Every ranking probability times Π\_{j=1}^{m−1}(u + j) is a polynomial in u of degree less than m. Alternating binomial sums over u = 1, …, m + 1 therefore vanish. This gives two mixtures with ⌊m/2⌋ + 1 and ⌊(m+1)/2⌋ components, both at most k when m ≤ 2k − 1.

## Remarks
- **Positive weights are needed.** The paper's parameter space is written with θ\_i ∈ [0, 1]. If an item could have weight 0 it would always come last, and four alternatives would behave like three. Then even the paper's theorem for k = 2, m = 4 would fail. So positive weights are the intended reading.
- **Partial orders.** Theorem 3 of Zhao and Xia (NeurIPS 2019, arXiv 1910.11721) says that if k-mixtures over m' alternatives are identifiable, then top-l₁ orders together with l₂-way orders identify k-mixtures over m ≥ m' alternatives when l₁ + l₂ ≥ m' (1 ≤ l₁ ≤ m − 1). Their Theorem 1 says that l₁ + l₂ ≤ 2k − 1 is not enough. With the theorem above, m' = 2k works for every k, so for these data l₁ + l₂ ≥ 2k is the exact condition when m ≥ 2k. This remark uses their two theorems and is not in the Lean file.
- Identifiability says nothing about how much data is needed. That can still be very large.

## What is checked
**Lean** (`lean/PlackettLuceMixtures.lean`, 706 lines, Lean 4.36.0 with Mathlib v4.36.0, under 10 seconds, no `sorry`, standard axioms only):
- `PLMix.linearIndependent_plProb`: at most m different models over m alternatives are linearly independent.
- `PLMix.identifiable_of_le`: the conjecture, with the paper's definition of identifiability.
- `PLMix.mixture_unique`: the stronger form that allows shared components.
- `PLMix.identifiable_iff`: for m ≥ 2, identifiable if and only if 2k ≤ m.

The ranking probability `plProb` is the paper's product formula, with a last factor equal to 1.

**Numerics.** `scripts/check.py` computes the smallest singular value of the matrix of ranking probabilities for structured families with m = 3, 4, 5. It stays away from 0 for m models and is 0 for the m + 1 models above.

## Earlier work
The case k = 2 and the bound m ≤ 2k − 1 are the paper's own Theorems 1 and 2. Zhao and Xia (NeurIPS 2019) call the case k ≥ 3 an open question, and Zhao, Liu and Xia (IJCAI 2022, arXiv 2006.03869) call it "still an open problem for any k ≥ 3". Zhang, Zhang, Loh and Liang (arXiv 2201.13132) prove generic identifiability for two-component mixtures. Li, Zhang, Wang and Zhang (MoPLEx, EMNLP 2026, arXiv 2608.25200, Proposition 4.1) prove identifiability in a different setting: partial rankings over a set enlarged by at least k extra alternatives whose scores are distinct in every component. Suleymanov (arXiv 2612.24954) proves generic identification from menu variation and cites only the 2k − 1 lower bound.

No earlier proof of the conjecture was found. The search covered the 61 works that OpenAlex lists as citing the paper (the 40 on arXiv were text-searched), arXiv searches on mixtures of Plackett–Luce, multinomial logit and ranking models, GitHub issues, code and READMEs, indexes of AI-written preprints and results, DataCite and web searches. Zhao's 2020 Rensselaer dissertation (*Efficient preference learning for AI-powered group decision-making*) could not be opened.
