# Removing the log factor from an episode-count lemma in reinforcement learning

**AI-assisted proof (Claude)**

**Lean status:** not complete. Theorem 1 (the lemma without log T, the conjecture, and the two sharpness statements) is complete in Lean. Theorem 2, the consequence for the algorithm, is by hand and uses the paper's Lemmas 2 to 4.

## The problem

V. Boone and B. Gaujal, *The Regret of Exploration and the Control of Bad Episodes in Reinforcement Learning* (ICML 2023, PMLR 202), bound the number of episodes of their algorithm UCRL2-PT with this lemma.

**Lemma 13.** Let T ≥ 3, fix λ ≤ T, let ω ∈ (0,1], and let (x\_n), n ≥ 1, be integers with x\_1 = 1 and

  x\_{n+1} ≥ (1 + (λ x\_n/T)^ω) x\_n.  (1)

If x\_n ≤ T then n ≤ 3 (T/λ)^{ω/(ω+1)} log T.

They add: "We further conjecture that the log(T) is not necessary, i.e., that if x\_n ≤ T then n = O((T/λ)^{ω/(ω+1)})." Boone's 2024 PhD thesis (*Optimal Regrets in Markov Decision Processes*, Lemma IV.9) repeats the conjecture.

## Results

Write A = (T/λ)^{ω/(ω+1)} and Λ = log(max(1, log₂ λ)) / log(1+ω), so Λ = 0 for λ ≤ 2.

**Theorem 1.** For all T, λ > 0 and ω ∈ (0,1]: if x\_n ≤ T then n ≤ (1 + 2/ω) A + 3 + Λ.

- **The conjecture is true for fixed λ and ω**, which is how the lemma is stated. For ω = 1 and λ ≤ 2 the bound is 3√(T/λ) + 3.
- **It is false with one constant for all λ ≤ T**, even for ω = 1. Take x\_1 = 1, x\_{n+1} = x\_n + x\_n², T = λ = x\_N. Then A = 1, but N terms are ≤ T. So a term such as Λ, of size log log λ, is needed.
- **The power is optimal.** If λ ≥ 1/T, some admissible sequence has x\_n ≤ T for every n ≤ A.

**Theorem 2 (consequence for UCRL2-PT).** Let H = D sp(r) and ℓ = log(4SAT³/δ). On the paper's good event, with κ₁, κ₂, α, S, A, H fixed, the number of episodes satisfies

  K ≤ 96 H S^{3/2} A √(T ℓ/(α log T)) + 40 H √(κ₁ T/(α log T)) + O(T^{1/3} (log(κ₂T)/log T)^{1/3}) + O(log T).

For fixed δ, or δ = T^{-c}, this is O(√T). The paper's Theorem 2 has √T log(SAT).

This is a small to modest result: the proof of Theorem 1 is short. The change concerns the number of episodes. The paper's regret bound is stated up to logarithms, so its form does not change. A later rule by Boone (arXiv 2502.06480, COLT 2025) uses only O(log T) episodes.

## Proof of Theorem 1

Put a = λ/T, so A = a^{-ω/(ω+1)}. By (1) the sequence is strictly increasing, so x\_n ≥ n.

**While a x\_k ≤ 1.** Let u = (a x\_k)^ω ≤ 1. For u, ω ∈ [0,1], Bernoulli's inequality gives (1+u)^{-ω} = (1 − u/(1+u))^ω ≤ 1 − ωu/(1+u) ≤ 1 − ωu/2. Since u x\_k^{-ω} = a^ω,

  x\_{k+1}^{-ω} ≤ (1+u)^{-ω} x\_k^{-ω} ≤ x\_k^{-ω} − (ω/2) a^ω.  (2)

Let N = ⌈A⌉. Then x\_N ≥ N ≥ A, so x\_N^{-ω} ≤ A^{-ω} = A a^ω. Suppose a x\_k ≤ 1 for all k < n, and n > N. Adding (2) for k = N, …, n−1 and using x\_n^{-ω} ≥ 0 gives (n−N)(ω/2) a^ω ≤ A a^ω, so n − N ≤ 2A/ω. In all cases n ≤ (1 + 2/ω) A + 1.

**Once a x\_k > 1.** Let m be the first such index, and z\_k = a x\_k. Then z\_{k+1} ≥ z\_k + z\_k^{1+ω}. Hence z\_{m+1} ≥ 2, and z\_{k+1} ≥ z\_k^{1+ω} gives z\_{m+1+j} ≥ 2^{(1+ω)^j}. If x\_{m+1+j} ≤ T then z\_{m+1+j} ≤ λ, so (1+ω)^j ≤ log₂ λ and j ≤ Λ.

The first part bounds m, so n ≤ m + 1 + Λ ≤ (1 + 2/ω) A + 2 + Λ in the second case. This proves the theorem. ∎

**Optimality.** Let x\_{n+1} = max(n+1, ⌈(1 + (a x\_n)^ω) x\_n⌉). If x\_n = n ≤ A, then (an)^ω n = a^ω n^{1+ω} ≤ a^ω A^{1+ω} = 1, so x\_{n+1} = n+1. Thus x\_n = n for n ≤ A. Also A ≤ T when 1/λ ≤ T, because T/λ ≤ T² and 2ω/(ω+1) ≤ 1. ∎

## Proof of Theorem 2

This uses the paper's Appendix A.2 and changes only the counting. An episode is *standard* if N\_{t\_{k+1}}(z) < 2N\_{t\_k}(z) for every z visited in it, and each such z was visited before. There are O(SA log T) other episodes. By (A.16) and Lemmas 2 to 4 of the paper, each standard episode, with t = t\_k and t' = t\_{k+1}, satisfies for some z one of

- (A) (1/(16H)) √(α log t'/t') ≤ 4 √(Sℓ) √(N'−N)/N,
- (B) (1/(16H)) √(α log t'/t') ≤ √(κ₁ log(κ₂T)) (N'−N)/N^{3/2},
- (C) (1/(16H)) √(α log t'/t') ≤ √κ₁ (t'−t)/(2t),

where N and N' are the visit counts of z at t and t'. The paper replaces log t'/t' by log T/T in all three. We do this only in (A) and (B). (The function log t/t is decreasing for t ≥ 3.)

**Type A.** For each z the counts satisfy (1) with ω = 1 and λ = α log T/(2¹⁰H²Sℓ) ≤ α/(3·2¹⁰H²S), which is bounded in T. Theorem 1 (whose proof only needs x\_1 ≥ 1) gives at most 3√(T/λ) + O(1) = 96H√(STℓ/(α log T)) + O(1) episodes. Sum over the SA pairs z.

**Type B.** The same with ω = 1/2 and λ = α log T/(2⁸H²κ₁ log(κ₂T)), also bounded in T. This gives O((T/λ)^{1/3}) episodes for each z.

**Type C.** Let c = √α/(8H√κ₁), so t'−t ≥ c t √(log t'/t'). In a standard episode every visited pair has N' < 2N, so summing the counts gives t'−1 ≤ 2(t−1), hence t' ≤ 2t. Therefore

  √t' − √t = (t'−t)/(√t'+√t) ≥ c t √(log t)/(√(2t)·(1+√2)√t) = c √(log t)/(2+√2).

For episodes with t ≥ √T we have log t ≥ ½ log T, so √t grows by at least c√(log T)/5 each time, and there are at most 1 + 5√T/(c√(log T)) = 1 + 40H√(κ₁T/(α log T)) of them. For 3 ≤ t < √T the growth is at least c/4, which gives at most 1 + 4T^{1/4}/c episodes. ∎

## What is checked

- **Lean** (`lean/EpisodeCount.lean`, Lean 4.36.0 with Mathlib v4.36.0, no `sorry`, standard axioms only): `lemma13_sharp` (Theorem 1), `conjecture_true`, `lemma13_one`, `not_uniform`, `order_optimal`. This covers the lemma and the conjecture.
- **By hand only:** Theorem 2, which relies on the paper's Lemmas 2 to 4.
- **Numerics** (`check.py`): the slowest sequence obeys the bound of Theorem 1 for T = 10 to 10¹², ω = 1, 1/2, 1/4, and λ from 0.01 to T.

## Earlier work

No earlier proof was found (searched 29 December 2026): GitHub issues, code and READMEs, indexes of AI-written preprints and results, DataCite, a web search, and the works OpenAlex lists as citing the paper: Boone's thesis (which repeats the conjecture as open), arXiv 2502.06480, arXiv 2505.18064 and arXiv 2311.18437, read in full text. The fifth citing work, *Data-Driven Rules for Multidimensional Reflection Problems* (SIAM/ASA J. Uncertainty Quantification, 2024), was not read.
