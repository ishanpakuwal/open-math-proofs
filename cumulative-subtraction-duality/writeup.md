# The duality conjecture for truncated cumulative subtraction games is true

**AI-assisted proof (Claude)**

## The question

G. Cohensius, U. Larsson, R. Meir and D. Wahlstedt, *Cumulative subtraction games*, Electronic Journal of Combinatorics 26(4) (2019), P4.52; arXiv:1805.09368 (v3, 2020).

In cumulative subtraction (CS) with action set S, two players, Positive and Negative, alternately remove s ∈ S pebbles from a heap (only if at least s remain). Positive adds s to a common score and Negative subtracts it. The outcome is o(x) = max_{s ∈ S, s ≤ x} (s − o(x − s)), with o(x) = 0 when x < min S (Definition 2). opt(x) is the largest maximizing action (Definition 3). The game converges at ξ(S) if opt(y) = max S for all y ≥ ξ but opt(ξ − 1) ≠ max S (Definition 4).

For the truncated games S = {a, a+1, …, m} with 1 ≤ a ≤ m − 1, the interval of convergence tr^m_a is the j with ξ(S) ∈ {2(j−1)m, …, 2jm} (Definition 11). Let x^m be the set of values tr^m_a over a, listed as x_1 < x_2 < … < x_K. Let Δ_i = x_{i+1} − x_i and M_j = #{a : tr^m_a = x_j}.

**Conjecture 16 (Duality).** For all m ≥ 2:
- #x^m = ⌊√(4m − 7)⌋ (OEIS A000267);
- the first differences equal the multiplicities in reverse order: M_{K+1−i} = Δ_i.

(The paper prints the second part as "M_{m+1−a} = Δ^m_a". Its own example, m = 10 with Δ = (1, 1, 2, 4) and M listed as (4, 2, 1, 1), shows that the reversal is over the K values. We prove the reading M_{K+1−i} = Δ_i for 1 ≤ i ≤ K−1. For m = 10 the values are x = (1, 2, 3, 5, 9), the multiplicities are (1, 4, 2, 1, 1), and the paper's list omits the 1 for x_1.) The authors checked many cases up to m = 200 and wrote that they had "no means of explaining this proposed duality".

## Result

**Theorem.** For every m ≥ 2 and 1 ≤ a ≤ m − 1, with d = m − a:

1. (Exact optimal play.) Write x = 2mj + r with 0 ≤ r < 2m, and z_j = max(0, a − jd), z_{−1} = m. Then
   o(x) = 0 if r < z_j; r if z_j ≤ r ≤ m; m if m ≤ r < m + z_j; and 2m − r if r ≥ m + z_j.
   Also opt(x) = r + m − z_{j−1} if max(z_j, 1) ≤ r < z_{j−1}, and opt(x) = m otherwise.
2. (Convergence.) Let J = ⌊(a−2)/d⌋ + 1 for a ≥ 2, and J = 0 for a = 1. Then ξ(S) = 2mJ + z_{J−1}, and tr^m_a = ⌈(m−1)/(m−a)⌉.
3. (Conjecture 16.) Both parts hold.

Everything is proved in Lean 4 with Mathlib, with nothing assumed (`CumulativeSubtraction.lean`).

## Proof

**Part 1** is a direct check that the closed form satisfies the recursion. For a heap x = 2mj + r and an action s ∈ [a, m], the position x − s lies in row j (if s ≤ r) or in row j − 1 (if s > r). So s − o(x − s) is a piecewise-linear expression in r, s, m, a, z_j and z_{j−1}, where z_j = z_{j−1} − d (truncated at 0). Comparing the cases shows that the claimed value is attained at the claimed action, and that no action does better. It also shows that every larger action does strictly worse, which is the tie-break of Definition 3. Uniqueness of the outcome follows by strong induction.

**Part 2.** By Part 1, opt(x) ≠ m only on the stretches max(z_j, 1) ≤ r < z_{j−1}. Since z_j ≤ 1 for j ≥ J and z_{J−1} ≥ 2, the last such heap is x = 2mJ + z_{J−1} − 1, where opt = m − 1. So ξ = 2mJ + z_{J−1}. Since 2 ≤ z_{J−1} ≤ m, ξ lies strictly inside the (J+1)-th interval, and J + 1 = ⌈(m−1)/d⌉.

**Part 3.** As a runs over 1, …, m−1, d = m − a runs over 1, …, m−1, and ⌈(m−1)/d⌉ = ⌊N/d⌋ + 1 with N = m − 2. So x^m is the set W = {⌊N/d⌋ : 1 ≤ d ≤ N+1} shifted by 1, with the same gaps and multiplicities. On W:

- ψ(w) = ⌊N/(w+1)⌋ maps W to itself, is an involution on W, and reverses order. So ψ(w_i) = w_{K+1−i}.
- The successor of w ∈ W (w < N) is ⌊N/ψ(w)⌋.
- The multiplicity of u ≥ 1 is ⌊N/u⌋ − ⌊N/(u+1)⌋.

Hence M(w_{K+1−i}) = M(ψ(w_i)) = ⌊N/ψ(w_i)⌋ − ψ(ψ(w_i)) = w_{i+1} − w_i, which is the duality.

For the count, w ∈ W with w(w+1) ≤ N exactly when 2w + 1 ≤ s = ⌊√(4N+1)⌋, and all such w lie in W; there are ⌈s/2⌉ of them. ψ maps the remaining elements of W one-to-one onto these, except for a fixed point, which exists exactly when s is odd. So |W| = s = ⌊√(4m−7)⌋.

## What Lean checks

`CumulativeSubtraction.lean` (Lean 4.36, Mathlib v4.36; about 660 lines; no `sorry`; axioms propext, Classical.choice, Quot.sound only).

- `CumSub.IsOutcome`, `CumSub.IsOpt`: Definitions 2 and 3 for S = {a, …, m}, stated literally (the outcome as the greatest value of s − o(x − s), and opt as the greatest maximizing action).
- `CumSub.F_isOutcome`, `CumSub.outcome_unique`: the closed form is the outcome, and the outcome is unique.
- `CumSub.G_isOpt`: the closed form of opt.
- `CumSub.converges`: Definition 4 at ξ = `CumSub.xi`.
- `CumSub.tr_formula`: ξ ∈ {2(j−1)m, …, 2jm} if and only if j = ⌈(m−1)/(m−a)⌉.
- `CumSub.conj16_card`: #x^m = Nat.sqrt(4m − 7).
- `CumSub.conj16_duality`: M_{K+1−i} = x_{i+1} − x_i, using `Finset.orderEmbOfFin` for the sorted values.

## Computer checks

`check.py` computes o and opt from Definitions 2 and 3 by brute force for every m ≤ 40 and 1 ≤ a ≤ m − 1. It confirms the closed forms, ξ, tr^m_a and both parts of the conjecture with no mismatch (`check_output.txt`).

## Earlier work

We searched arXiv, the web, GitHub (repositories and issues) and DataCite/Zenodo in December 2026 and found no proof or claim of Conjecture 16. A 2025 paper on the self-interest variant (Bhagat, Kulkarni, Larsson, arXiv:2510.24280) cites the EJC paper, and others have worked on that paper's own conjectures. The latest arXiv version (v3, February 2020, after the journal version) still states Conjecture 16 as open. We could not open the EJC journal PDF.
