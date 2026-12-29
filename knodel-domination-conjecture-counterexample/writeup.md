# Conjecture 4.1 on domination in Knödel graphs is false

**AI-assisted proof (Claude)**

**Lean status:** Complete for the counterexample n = 24 (`Knodel.conjecture41_false`). The infinite family (from the paper's own Corollary 3.6) and the value γ(KG\_22) = 6 are not in Lean.

## The question

For even n, the Knödel graph KG\_n has vertex set ℤ/n. Two vertices x, y are adjacent when x + y ≡ 2^t − 1 (mod n) for some t = 1, …, ⌊log₂ n⌋. Racicot and Rosso, *Domination in Knödel graphs*, Discrete Math. Theor. Comput. Sci. 24(1) (2022), #16 (arXiv:2102.00505), prove γ(KG\_n) ≤ n/p when an odd prime p ≤ ⌈log₂ n⌉ divides n and 2 is a primitive root mod p (Theorem 2.4). They then state, as Conjecture 4.1:

> Let n be even and let p ≤ ⌈log n⌉ be an odd prime such that 2 is a primitive root modulo p. Then γ(KG\_n) ≤ ⌈n/p⌉.

(All logarithms in the paper are base 2.)

## Result

**Theorem.** Conjecture 4.1 is false. For n = 24 and p = 5 (with ⌈log₂ 24⌉ = 5, and 2 a primitive root mod 5), it claims γ(KG\_24) ≤ 5, but γ(KG\_24) = 6. It fails for infinitely many n.

**Proof for n = 24.** KG\_24 is 4-regular and bipartite: x + y is odd, so its two parts are the 12 even and the 12 odd vertices. Let D dominate KG\_24, with d\_E even and d\_O odd vertices. Each even vertex is in D or has an odd neighbour in D, and each odd vertex has 4 neighbours. So

* 12 ≤ d\_E + 4 d\_O, and likewise
* 12 ≤ d\_O + 4 d\_E.

If d\_E + d\_O ≤ 5, the first inequality gives d\_E ≤ 2 and the second gives d\_E ≥ 3, which is impossible.

**Infinitely many counterexamples.** This is the paper's own Proposition 3.5 and Corollary 3.6: a k-regular bipartite graph on 2j(k+1) + r vertices with 4 ≤ r < k + 1 has γ > 2j + 1. Take k = ⌊log₂ n⌋ with k + 1 a prime that has 2 as a primitive root (3, 5, 11, 13, 19, …). Take n even and not a power of 2, so that ⌈log₂ n⌉ = k + 1 and p = k + 1 is allowed, and with n ≡ r (mod 2(k+1)) for some 4 ≤ r ≤ k. Then ⌈n/p⌉ = 2j + 1 < γ(KG\_n). Examples are n = 24, 34 (k = 4) and every even n in (2^10, 2^11) with n mod 22 ∈ {4, …, 10} (k = 10). The paper does not remark that Conjecture 4.1 conflicts with its Corollary 3.6.

**Computed, not proved in Lean.** We found exact domination numbers by integer programming (CP-SAT) for even n ≤ 80 and for many larger n (scripts/exact\_values\_n6\_to\_130.txt). Brute force over all sets of size ⌈n/p⌉ confirms the violations n = 22, 24, 26, 28, 34. The smallest counterexample is n = 22: γ(KG\_22) = 6 > 5. The counting argument above does not reach n = 22, 26 or 28. No other n ≤ 80 fails the bound. Conjectures 4.2 and 4.3 are not affected.

## Lean

`lean/Knodel.lean` (105 lines, sha256 6bc2907b…) compiles with Lean 4.36 and Mathlib in about 8 seconds. `#print axioms Knodel.conjecture41_false` reports only `propext`, `Classical.choice` and `Quot.sound`. It does not use `native_decide`.

* `KG n : SimpleGraph (Fin n)` is the paper's definition.
* `Conjecture41` is stated as in the paper, with `p ≤ Nat.clog 2 n` and `IsPrimitiveRoot (2 : ZMod p) (p - 1)`. The bound γ ≤ ⌈n/p⌉ is written as the existence of a dominating set with at most `(n + p - 1) / p` vertices.
* The headline `Knodel.conjecture41_false : ¬ Conjecture41` follows from `no_small_dominating`: no set of at most 5 vertices dominates `KG 24`. That proof is the counting argument above. Bipartiteness and the degree bound of `KG 24` are checked by `decide`.

The infinite family and the n = 22 value are not in Lean.

## Earlier claims and related work

This result points out a contradiction and gives a short proof; it is not the discovery of a new value. The paper's own Corollary 3.6 already implies the counterexample at n = 24 and infinitely many others, but the paper does not remark on the conflict with Conjecture 4.1. Google DeepMind's Lean formalization of the paper (google-deepmind/formal-papers-2021, arxiv/2102.00505, `knodelGraph_twentyfour_remainder_witness`, and `SimpleGraph.knodelGraph_twentyfour_dominationNumber` in its PaperLib) proves γ(KG\_24) = 6. Next to it, it formalizes Conjecture 4.1 as an open `Prop` (`SimpleGraph.KnodelModPrimeDominationConjecture`), without noting that the two contradict each other; its README, as of 29 December 2026, lists Conjectures 4.1 to 4.3 as open.

Also related: Mojdeh et al., *Domination in 4-regular Knödel graphs* (Open Math. 2018), which gives exact values for 16 ≤ n < 32.

No claim of a refutation found. We searched GitHub issues and code by arXiv id and topic, indexes of AI-written preprints and results (no Knödel titles), GitHub pull requests, and both OpenAlex citers of the journal version (neither is about this).

## Scripts

`scripts/exact_domination_cpsat.py` computes exact domination numbers and checks the conjectured bound.
