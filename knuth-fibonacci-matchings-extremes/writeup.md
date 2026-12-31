# The extreme search trees in Knuth's "Fibonacci matchings" note

**AI-assisted proof (Claude)**

**Status.** Both of Knuth's yes/no questions are answered (no, and no) in Lean, together with the exact minimum, the uniqueness of its two minimisers (n ≥ 5), the exact swap gain 18·U_{m−3}, and an exponential gap between the maximum and Knuth's order. Only the exact growth constants β and α are by hand (Lean uses rational rates). The true maximum and its growth rate stay open.

## Source and reading

D. E. Knuth, *Asymptotic size of search trees for Fibonacci matchings* (unpublished note, 4 Feb 2020, revised 5 Feb 2020),
https://cs.stanford.edu/~knuth/papers/fibonacci-matchings.pdf. The note's three toy problems come from
Diaconis and Kolesnik's sequential-importance-sampling paper (arXiv 1907.02333). The "Extremes" section reads:

> "Does the permutation in problem 1 minimize the search tree size? Does the permutation in problem 2 maximize it? I leave those questions to the reader."

Problem 1's permutation is the identity 1 2 … n. Problem 2's is 2 5 … (3m−1) 3 6 … (3m) 1 4 … (3m−2), with n = 3m.

**Reading.** The questions name only these two permutations. They say nothing about asymptotics, a restricted class
of orders, or averages. We read them literally: for each n, compare the size of the search tree among all n!
orders. We answer that reading exactly, and the asymptotic reading as well.
- For the minimum, the leading constant differs, not only lower-order terms.
- For the maximum, the ratio grows exponentially.

## The model

Let p = p₁…pₙ be a permutation of [n] = {1,…,n}. The search assigns σ(p₁), σ(p₂), … in turn, with
σ(v) ∈ {v−1, v, v+1} ∩ [n]. A value already used as a mate is rejected. A complete assignment is exactly one of
the F_{n+1} Fibonacci matchings, since a permutation that moves no point by more than 1 is a product of disjoint
adjacent transpositions. The nodes on level k are the partial assignments to p₁…p_k that pass these checks.

For S ⊆ [n] let **N(S)** be the number of injective maps f : S → [n] with |f(v) − v| ≤ 1 for all v. Level k then
has N(P_k) nodes, where P_k = {p₁,…,p_k}. The tree size is

  T(p) = Σ_{k=0}^{n} N(P_k).

So T depends only on the chain ∅ = P₀ ⊂ P₁ ⊂ … ⊂ Pₙ = [n].

This matches every number in Knuth's note:
- the identity's total F_{n+4} − n − 3 + F_{n+1}, which is 10 and 19 at n = 3 and 4;
- the averages a₀…a₄ = 1, 2, 5, 10, 119/6;
- the level sizes 1, 3, 9, 18, 22, 20, 13 (total 86) in his n = 6 drawing for problem 2.

(Code: [scripts/fm2.py](scripts/fm2.py) does the brute force over all orders, and [scripts/swap.py](scripts/swap.py) gives the problem-2 numbers.)

Fibonacci numbers: F₀ = 0, F₁ = F₂ = 1.

## Answer 1: the identity is not minimal. The exact minimum.

**Theorem 1.** For n ≥ 2,

  min_p T(p) = F_{n+3} + 2F_{n+1} + F_{n−1} − n − 3,

which is exactly F_{n−2} below the identity's F_{n+4} + F_{n+1} − n − 3.
- For n ≥ 5 the minimum is attained exactly by p = 1 2 … (n−2) n (n−1) and by its mirror n (n−1) … 3 1 2, the
  image under v ↦ n+1−v.
- So for every n ≥ 3 the identity is not minimal. At n = 3, the order 1 3 2 gives 9 nodes and the identity 10.
- Asymptotically, T(identity)/min → (φ⁴+φ)/(φ³+2φ+φ⁻¹) ≈ 1.047. So the identity is not optimal even to
  leading order.

Values for n = 2…12: 5, 9, 18, 32, 56, 95, 159, 263, 432, 706, 1150. They agree with an exact minimisation over all
n! orders for n ≤ 9 ([scripts/fm2.py](scripts/fm2.py)), and over all chains of subsets for n ≤ 20 ([scripts/lev.c](scripts/lev.c)).

Since T(p) = Σ N(P_k), we have T(p) ≥ Σ_k m_k, where m_k = min_{|S|=k} N(S). Equality holds iff every P_k attains
m_k. Theorem 1 follows from Propositions 1–3 below.

**Lemma A (splitting off a shifted top).** Write S = {s₁ < … < s_k} ⊆ [n] with n ∉ S, and T_j = {s₁,…,s_j}. Let
A(T) be the number of maps counted by N(T) with f(max T) ≤ max T (A(∅) = 1). Then N(S) = Σ_{j=0}^{k} A(T_j).

*Proof.* Given f, let j be the largest i with f(s_i) ≤ s_i, or j = 0 if there is none. Then f(s_i) = s_i + 1 for
all i > j, and f restricted to T_j is counted by A(T_j). Conversely, take any j, any map g counted by A(T_j), and
shift s_{j+1},…,s_k up by one. This gives a valid f:
- g's images are at most s_j, because for i < j we have s_i + 1 ≤ s_j;
- the shifted images are at least s_{j+1} + 1 > s_j, so the two sets of images are disjoint;
- the shifted images are at most s_k + 1 ≤ n.
The two maps are mutually inverse. ∎

**Lemma B.** A(T) ≥ F_{|T|+1}, with equality iff T = {1,…,|T|}.

*Proof.* Induction on j = |T|. The cases j ≤ 1 are direct: A({1}) = 1 and A({t}) = 2 for t ≥ 2. Let t = max T,
T′ = T∖{t} and j ≥ 2.
- *Case t−1 ∈ T.* If f(t) = t, the rest must avoid slot t, which leaves exactly the maps counted by A(T′). If
  f(t) = t−1 and f(t−1) = t, the rest T″ = T∖{t−1,t} must avoid slot t−1, so we get at least A(T″) maps. So
  A(T) ≥ F_j + F_{j−1} = F_{j+1}.
  - Equality forces T′ = {1,…,j−1}, so T = {1,…,j}.
  - Conversely, for T = {1,…,j} these are the only maps. The only other choice, f(t−1) = t−2, forces a chain
    t−2 ↦ t−3 ↦ … that ends at slot 0.
- *Case t−1 ∉ T (t ≥ 2).* If f(t) = t, any map of T′ is allowed, because T′ ⊆ [1, t−2]. That gives N(T′) maps,
  and N(T′) > A(T′) when T′ ≠ ∅: send max T′ up and fix the rest. If f(t) = t−1, every map counted by A(T′) is
  still allowed. So A(T) ≥ 2A(T′) + 1 > F_{j+1}. ∎

**Proposition 1.** If n ∉ S and |S| = k, then N(S) ≥ Σ_{j=0}^{k} F_{j+1} = F_{k+3} − 1, with equality iff
S = {1,…,k}. By the mirror symmetry, the same bound holds when 1 ∉ S, with equality iff S = {n−k+1,…,n}.
(This follows from Lemmas A and B.)

**Proposition 2.** If 1, n ∈ S and 2 ≤ k = |S| ≤ n−2, then N(S) ≥ F_{k+3} − 1, with equality iff S = {1, n}.

*Proof.* Let c−1 = max([n]∖S), so the top run is R = [c, n], of length r = n−c+1 ≥ 1, and c−1 ≥ 2. Let
L = S ∩ [1, c−2], of size a = k − r ≥ 1. R maps into [c−1, n], and L maps into [1, c−1]. The two parts can only
clash at slot c−1. R has F_{r+1} maps that avoid slot c−1 and F_{r+2} − 1 that use it. Hence

  N(S) = N_{c−1}(L)·F_{r+1} + N_{c−2}(L)·(F_{r+2} − 1),

where N_u counts maps into [1, u]. Proposition 1 in [1, c−1] gives N_{c−1}(L) ≥ F_{a+3} − 1, strictly unless
L = [1, a].
- *(i) c−2 ∉ L, or c−2 ∈ L with a ≤ c−4.* By Proposition 1, or by induction on n, N_{c−2}(L) ≥ F_{a+3} − 1. So
  N(S) ≥ (F_{a+3}−1)(F_{r+3}−1), and

    (F_{a+3}−1)(F_{r+3}−1) − (F_{a+r+3}−1) = (F_{a+1}−1)(F_{r+2}−1) + (F_{a+2}−1)(F_{r+1}−1) ≥ 0.

  Equality holds iff a = r = 1, that is S = {1, n}.
- *(ii) c−2 ∈ L and a = c−3.* Then L = [1, c−2]∖{x} with 2 ≤ x ≤ c−3, so a ≥ 2. Proposition 3 gives
  N_{c−2}(L) ≥ F_{a+2} + F_a − 1. Then

    N(S) − (F_{a+r+3}−1) ≥ (F_{a+2}−1)(F_{r+1}−1) + (F_a−1)(F_{r+2}−1) ≥ 0,

  and the inequality is strict because L ≠ [1, a] makes the first bound strict.
- *(iii) a = c−2.* Then S = [n]∖{c−1}, which has k = n−1 and is excluded. ∎

**Proposition 3 (level n−1).** Splitting at the missing point x gives

  N([n]∖{x}) = F_x(F_{n−x+3} − 1) + (F_{x+1} − 1)F_{n−x+1}.

With y = n − x, the Fibonacci addition formula F_{a+b} = F_aF_{b+1} + F_{a−1}F_b (applied to F_{n+1} and F_{n−1}) gives the identity

  N([n]∖{x}) − (F_{n+1} + F_{n−1} − 1) = F_{x−2}F_{y−1} + (F_x − 1)(F_{y+1} − 1)   (F_{−1} = 1).

The right side is 0 at x = 2 (and x = n−1 by symmetry), F_{n−2} at x = 1 or n, and at least 1 for 3 ≤ x ≤ n−2.
So the minimum over x is F_{n+1} + F_{n−1} − 1, attained only at x ∈ {2, n−1} (n ≥ 4).

*Checks.* The closed form and the identity agree with brute force for n ≤ 60 (formula) and n ≤ 11 (all maps);
Lemmas A, B and Proposition 2 were checked by brute force for every S with n ≤ 10 ([scripts/chk.py](scripts/chk.py)).

*Proof of Theorem 1.*
- Levels k ≤ n−2 have m_k = F_{k+3} − 1 by Propositions 1 and 2. The level n−1 minimum comes from Proposition 3,
  and level n is F_{n+1}.
- Summing gives Σ_{k=0}^{n−2}(F_{k+3}−1) + F_{n+1} + F_{n−1} − 1 + F_{n+1} = F_{n+3} + 2F_{n+1} + F_{n−1} − n − 3.
- *Minimisers (n ≥ 5).* P₃ must be [1,3] or [n−2, n]. The set {1, n} is never part of a chain through these.
  Then P_k = [1,k] for k ≤ n−2, or the mirror chain. Finally P_{n−1} ⊃ [1, n−2] must be [n]∖{n−1}. ∎

## Answer 2: problem 2's order is not maximal, and is exponentially far from it

Write K_m for Knuth's order with n = 3m.

**Theorem 2 (a single swap).** For m ≥ 3, swapping p_{2m+1} = 1 and p_{2m+2} = 4 in K_m raises the tree size by
exactly 18·U_{m−3}. Here U = 1, 6, 34, 192, … is Knuth's sequence, with U_k = 6U_{k−1} − 2U_{k−2}. For m = 2,
exhaustive search gives 86 against a maximum of 90.

*Proof.* Only level 2m+1 changes. P_{2m} is made of the runs [3i−1, 3i] (i = 1…m), separated by single free
slots 3i+1. A run of length 2 with both side slots free has 2, 2, 2, 1 maps according to which side slots it uses
(none, left, right, both). So the transfer matrix on "is the slot to my right used?" is T = [[4,3],[2,2]], with
characteristic polynomial x² − 6x + 2. N(P_{2m}) = e₀ᵀ T^m e₀, which is Knuth's U_m − 2U_{m−1}.
- Adding 1 makes the first run [1,3], with counts (3, 4) by right-slot use.
- Adding 4 merges the first two runs into [2,6], with counts (F₈ − 1, E₂(4)) = (20, 26). Here E₂(u) = F_{u+5} − 4 − u
  counts the maps of a run of length u with both side slots free.
- The difference is (20,26) − (3,4)T = (0, 9), times T^{m−2}e₀, which equals 9·2U_{m−3}. ∎

Values (checked by computer for m = 3…8): gains 18, 108, 612, 3456, 19512, 110160.

**Theorem 3 (growth).** Let β = ((11+√93)/2)^{1/4} ≈ 1.792417. Knuth proves T(K_m) = Θ(α^n), with
α = (3+√7)^{1/3} ≈ 1.780631. Then

  max_p T(p) ≥ c·βⁿ, so max_p T(p) / T(K_m) ≥ c′(β/α)ⁿ → ∞.

*Proof.* Let Sₙ = [n] minus the multiples of 4, and take any order that passes through Sₙ. Then
T ≥ N(Sₙ) = uᵀ(M₁³M₀)^{⌊n/4⌋}w (up to a bounded boundary factor). Here M₀ and M₁ are the 8-state transfer matrices
for "v ∉ S" and "v ∈ S", which track the use of slots v−1, v, v+1. M₁³M₀ has nonzero eigenvalues given by
x² − 11x + 7 = 0, and its Perron root is (11+√93)/2 ≈ 10.3218 ([scripts/pat.py](scripts/pat.py)). Knuth's own level-2m pattern
gives x² − 6x + 2, that is α³ = 3+√7. ∎

We have not proved that β is the growth rate of the maximum. β is a guess: among all periodic membership
patterns of period up to 14, "1110" (leave out every fourth number) has the largest growth rate, and we found no
upper bound to match it (an LP extremal-norm attempt gives only 1.82). The exact maxima for n ≤ 24 ([scripts/mx.c](scripts/mx.c),
DP over subsets) are 90, 615, 4084, 25987, 162783, 999036, 6107697 at n = 6, 9, …, 24. Knuth's values are 86,
581, 3664, 22245, 131988, 771653, 4466868, so the ratio is already 1.37 at n = 24 and still rising.

## What Lean checks

[lean/FibonacciMatchings.lean](lean/FibonacciMatchings.lean) (one file, 1,527 lines, Lean 4 + Mathlib; standard axioms only, checked with
`#print axioms`; no `sorry`, `native_decide` or `bv_decide`). The search tree is defined from the search itself:
`nodes p k` is the set of maps g from the first k positions to [n] that are injective (the rejection rule) and
send p_i to p_i − 1, p_i or p_i + 1; `treeSize p` is the sum of their sizes over k = 0, …, n. N(S) appears only
as a working lemma (`level_card`), proved equal to the number of nodes on each level.

- **Theorem 1, minimum value and one minimiser, every n ≥ 2** (`knuth_min`, with n = m + 2): every order has
  T(p) + n + 3 ≥ F_{n+3} + 2F_{n+1} + F_{n−1}, with equality for 1 … (n−2) n (n−1).
- **The identity is exactly F_{n−2} above the minimum** (`treeSize_id`).
- **Uniqueness of the minimisers, every n ≥ 5** (`min_unique`): T(p) equals the minimum if and only if p is
  1 … (n−2) n (n−1) or its mirror n (n−1) … 3 1 2. (For n = 4 there are six minimisers, so n ≥ 5 is needed.)
- **Theorem 2, problem 2's order is not maximal, every m ≥ 2.** For m ≥ 3, swapping p_{2m+1} and p_{2m+2} raises
  T by exactly 18·U_{m−3} (`knuth_swap_gain`; U = 1, 6, 34, 192, … with U_{k+2} + 2U_k = 6U_{k+1}, `U_rec`).
  For m = 2, T = 86 for Knuth's order and 90 for 2 5 3 4 1 6 (`knuth_not_max_two`).
- **Theorem 3, in a rational form** (`knuth_far`, `knuth_ratio_unbounded`): for every C, once m is large enough,
  some order on n = 3m elements has at least C times as many nodes as Knuth's order. Lean proves this with
  rational rates instead of β and α: 20^{m+1}·T(K_m) ≤ (3m+1)·62·113^m (`knuth_ub`, a weighted norm on the search
  automaton), and the order that takes the numbers ≢ 0 (mod 4) of [1, 12t] first, t = ⌊m/4⌋, has
  3·10^{3t−1}·T ≥ 19·103^{3t−1} (`sk_lb`). Since 103³·20⁴ > 113⁴·10³, the ratio grows exponentially.
  The exact growth constant β of that order, and the statement max T ≥ c·βⁿ, are hand proofs only.

## Earlier claims

We found no earlier proof. Searched: GitHub issue, code and README searches (the note's title, "Fibonacci matchings" with Knuth, Diaconis and Kolesnik, arXiv 1907.02333); indexes of AI-written preprints and results; OpenAlex (the papers citing Diaconis and Kolesnik's journal version, Ann. Appl. Probab. 2023); DataCite (Zenodo). Neininger and Straub (AofA 2022) treat the Diaconis–Kolesnik estimators (a central limit theorem), not the size of the search tree over orders. Knuth's note (latest version 5 Feb 2020) still leaves both questions to the reader.

## Limits

- Lean covers everything above except the exact constants β and α in Theorem 3 (Lean has rational rates instead).
- Theorem 3 is a lower bound for the maximum. The exact maximum and its growth rate are not determined.
- Knuth's note is not on arXiv; the questions were read from the PDF on his site.
