# Wilf equivalence versus cross equivalence of permutations in the generalized factor order (Hadjiloucas–Michos–Savvidou, Problem 1)

**AI-assisted proof (Claude)**

## The question

D. Hadjiloucas, I. Michos and C. Savvidou, *On super-strong Wilf equivalence classes of permutations*, arXiv:1611.04014, Electron. J. Combin. 25(2) (2018) #P2.54, Section 6.

Words are compared in the generalized factor order on P\*: u ≤ w if some factor v of w with |v| = |u| has u_i ≤ v_i for all i. Put F(u; t, x) = Σ_{w ≥ u} t^{|w|} x^{||w||}, where ||w|| is the sum of the letters. Two words u and v are **Wilf equivalent** (u ∼ v) if F(u) = F(v).

For a permutation u ∈ S_n and a letter i, let i⁺(u) be the multiset of distances in u between i and the letters larger than i. Permutations u and v are **cross equivalent** (u ∼⁺ v) if i⁺(u) = i⁺(v) for every i. The authors show that super-strong Wilf equivalence implies cross equivalence, and they write [u] and [u]⁺ for the Wilf class and the cross class of u.

> **Problem 1.** Is it true that [u] ⊆ [u]⁺, or do there exist words v ∈ [u]⁺ such that v ≁ u?

## Result

1. **Cross equivalence does not imply Wilf equivalence.** The permutations u = 214356 and v = 215634 are cross equivalent but not Wilf equivalent. So v ∈ [u]⁺ while v ≁ u. This is the smallest length where it happens: for n ≤ 5, Wilf classes and cross classes coincide.
2. **Wilf equivalence implies cross equivalence for n ≤ 8.** For every n ≤ 8 and every u ∈ S_n, [u] ⊆ [u]⁺. This is exact, not sampled. Whether [u] ⊆ [u]⁺ holds for all n stays open.

Counts. The middle column counts classes of the truncated cluster invariant defined below. That count is a lower bound for the number of Wilf classes.

| n | cross classes | classes of the truncated cluster invariant | cross classes that split |
|---|---|---|---|
| 3 | 2 | 2 | 0 |
| 4 | 5 | 5 | 0 |
| 5 | 21 | 21 | 0 |
| 6 | 108 | 126 | 18 |
| 7 | 737 | 922 | 185 |
| 8 | 5,795 | 7,739 | 1,698 |

## Proof

**The invariant.** By the Goulden–Jackson cluster method, as used by Kitaev, Liese, Remmel and Sagan and by Pantone and Vatter, the generating function of words avoiding u is

  1 / (1 − t·x/(1−x) − C_u(t, x)).

Here C_u = Σ_clusters (−1)^{k} t^{ℓ} Π_p x^{r_p}/(1−x). A cluster of length ℓ is a set of k embedding positions 0 = e_1 < ⋯ < e_k = ℓ − n with consecutive gaps at most n − 1, and r_p is the largest letter of u that any of these embeddings places at position p. Since F(u) = (all words) − (avoiders), u ∼ v exactly when C_u = C_v. So if the coefficients of t^ℓ in C_u and C_v differ for some ℓ, then u ≁ v.

**Part 1.** Clusters of length 9 for n = 6 are the sets {0, 3} ∪ T with T ⊆ {1, 2}. Up to the common factor (1−x)^{−9}, a direct computation of the four clusters gives

* for u = 214356: x^{35} − x^{38} − x^{40} + x^{41},
* for v = 215634: x^{35} − 2x^{39} + x^{41}.

For both words the coefficients for lengths 6, 7 and 8 agree, so the avoidance generating functions first differ at t^9.

As an independent check, `independent_count.py` counts avoiders directly, with a transfer matrix over the last five letters (letters ≥ 6 merged) and no cluster method. Among words of length 9 with letter sum 38, exactly 37,350,893 avoid 214356 and 37,350,894 avoid 215634. So F(u) ≠ F(v).

They are cross equivalent. For both, i⁺ for i = 1, …, 5 is {1,1,2,2,3}, {1,2,4,5}, {1,3,4}, {2,3}, {1}. (The cross class has 8 elements and splits into two Wilf classes: {214356, 214365, 563412, 653412} and {215634, 216534, 435612, 436512}.)

**No example for n ≤ 5.** Here cross-equivalent permutations must be shown to have equal C_u at every length, not just up to a cut-off. Reading positions one at a time and remembering which of the last n − 1 positions start an embedding generates C_u with at most 2^{n−1} states. So C_u, with the common factors 1/(1−x) absorbed into t, is t^n times a rational function of t with numerator and denominator of degree at most 2^{n−1}. Two such series are equal as soon as their coefficients agree up to t^{n+2^n}. `small_n.py` checks this for every cross class with n ≤ 5, and none splits. Together with Part 2, the Wilf classes and the cross classes coincide for n ≤ 5.

**Part 2.** `classes.py` groups all permutations of [n] by the coefficients of t^ℓ in C_u for all ℓ ≤ L (L = 3n for n ≤ 5, L = 20 for n = 6 and 7, L = 17 for n = 8). Truly Wilf-equivalent permutations have equal truncated invariants. So each true Wilf class lies inside one class of the truncated invariant. The program checks that every class of the truncated invariant lies inside a single cross class. Hence [u] ⊆ [u]⁺ for all u with n ≤ 8. (For n = 8, truncating at L = 12 is not enough, but L = 15 already is.)

## Remarks

* The example also fits the authors' Example 6. There, at n = 8, a cross class splits into several super-strong classes. Our split at n = 6 shows that such splits can be genuine Wilf inequivalences, not just failures of the stronger notion.
* The truncated classes for n = 6 (126 of them) need not be the true Wilf classes. Two permutations with equal truncated invariant could still differ at a longer length. Only the "≠" direction is used above.

## Earlier claims

**Claimed earlier, by about three days.** [MathNotSlop](https://github.com/alexlegeartis/MathNotSlop/tree/main/results/combinatorics/hadjiloucas-michos-savvidou-cross-wilf) (23 December 2026) states the same negative answer, with the pair 215364 and 214536. It also states that length six is the smallest possible and that examples exist in every larger length. It does not treat the converse, and has no Lean. We read the statements, not the proof. The example here was found separately and is checked in Lean.

Our first searches missed it. They covered: the authors' follow-up paper (Michos–Savvidou, arXiv:1803.08818, DMTCS 21(2) 2019, which enumerates super-strong classes and does not address Problem 1); web searches; GitHub code search ("super-strong Wilf", author names), including the kolinhuang0427/open-math-results and the-omega-institute repositories; Zenodo; and the 10m-u open-problems catalog (not listed).

## Lean check

`WilfCross.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound).

* **Checked:** 214356 and 215634 are cross equivalent and not Wilf equivalent (`cross_not_wilf`). Among words of length 9 with letter sum 38, exactly 37,350,893 avoid 214356 and 37,350,894 avoid 215634 (`avoiders`), by inclusion–exclusion over the four possible positions, without the cluster method.
* **Assumed:** nothing.
* **By script:** the inclusion [u] ⊆ [u]⁺ for n ≤ 8 (Part 2), the table of class counts, and that no example exists for n ≤ 5.
