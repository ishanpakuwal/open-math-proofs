# The largest ℓ1-segment in the symmetric group

**AI-assisted proof (Claude)**

## The question

For permutations u, v of [n] = {1, …, n} let D(u, v) = Σ_i |u(i) − v(i)|. The segment from the identity to u is

  [id, u] = { v ∈ S_n : D(id, v) + D(v, u) = D(id, u) },

and v ∈ [id, u] exactly when min(i, u(i)) ≤ v(i) ≤ max(i, u(i)) for every i (Zara's condition (1.1)).

C. Zara, *Cardinality of ℓ1-segments and Genocchi numbers*, arXiv:1304.5798 (2013), writes in the abstract and introduction: "Experimental data suggests that the maximal cardinality of a segment [id, u] in S_n is attained for

  u = w_n = (m+1 m+2 … 2m 1 2 … m) if n = 2m, and (m+1 m+2 … 2m+1 1 2 … m) if n = 2m+1."

Zara's theorem (proved there by explicit bijections with Dumont permutations) is that #[id, w_n] is a Genocchi number (A099960: 1, 2, 3, 8, 17, 56, 155, 608, 2073, 9440, …).

## Result

**Theorem.** For every n ≥ 1 and every u ∈ S_n, #[id, u] ≤ #[id, w_n].

So the observation in Zara's paper is true, and the largest segment has the Genocchi cardinality that Zara computed.

Computed, not proved: w_n is the only maximiser for even n, and w_n and w_n⁻¹ are the only two for odd n. This was checked for every n ≤ 10 (`scripts/s.c`).

## Proof

### 1. Interval boards

A *board* is a family I_1, …, I_n of intervals in [n]. Write per(I) for the number of permutations v with v(i) ∈ I_i for all i. Then #[id, u] = per(B_u), where B_u consists of the intervals J_i(u) = [min(i, u(i)), max(i, u(i))]. Three facts:

(a) per(I) does not change if the intervals are permuted among the rows. If σ permutes the rows, then v ↦ v ∘ σ is a bijection. So per depends only on the multiset of intervals.

(b) per(I) can only grow if one interval is replaced by a larger one.

(c) **Uncrossing.** Let I_i = [p, s] and I_j = [q, r] with p < q ≤ r < s (strictly nested). Replace them by I_i' = [p, r] and I_j' = [q, s], keeping the other rows. Then per(I) ≤ per(I').

*Proof of (c).* Take v counted by per(I). If v(i) ≤ r, then v(i) ∈ [p, r] and v(j) ∈ [q, r] ⊆ [q, s], so v is counted by per(I'); keep it. If v(i) > r, let v' be v with the values in rows i and j exchanged. Then v'(i) = v(j) ∈ [q, r] ⊆ [p, r] and v'(j) = v(i) ∈ (r, s] ⊆ [q, s]. So v' is counted by per(I'). The map is injective: images of the first kind have value at most r in row j, and images of the second kind have value greater than r there. ∎

### 2. Moves that do not decrease #[id, u]

Call row i of u an *up-row* if u(i) > i, a *down-row* if u(i) < i, and *fixed* if u(i) = i. For i < j let u^{ij} be u with the values u(i) and u(j) exchanged. Each move below replaces u by u^{ij}, and in each case #[id, u^{ij}] ≥ #[id, u].

* **(M1) Two nested up-rows:** i < j, both up-rows, u(i) > u(j). Then J_j ⊂ J_i strictly, and u^{ij} has the uncrossed pair [i, u(j)], [j, u(i)], so (c) applies.
* **(M1′) Two nested down-rows:** i < j, both down-rows, u(i) > u(j). Then J_i = [u(i), i] ⊂ [u(j), j] = J_j strictly, and u^{ij} has the uncrossed pair [u(j), i], [u(i), j], so (c) applies.
* **(M2) Growing pair, first kind:** i < j with i ≤ u(i) < u(j) ≤ j. The intervals [i, u(i)] and [u(j), j] become [i, u(j)] and [u(i), j]. These contain the old intervals row by row, so (b) applies.
* **(M2′) Growing pair, second kind:** i < j with u(i) ≤ i and j ≤ u(j). The intervals [u(i), i] and [j, u(j)] become [i, u(j)] ⊇ [j, u(j)] and [u(i), j] ⊇ [u(i), i]. After exchanging the two rows, which (a) allows, this is (b) again.

Let ℓ1(u) = D(id, u) and let inv(u) be the number of inversions. Moves (M1) and (M1′) keep ℓ1 and lower inv, because they exchange an inverted pair. Moves (M2) and (M2′) raise ℓ1, by 2(u(j) − u(i)) and 2(j − i). So every move strictly increases (ℓ1, −inv) in lexicographic order.

Note on (M2′): it compares the two intervals *as a multiset*, not row by row. The new interval of row i is [i, u(j)], which does not contain row i's old interval [u(i), i]. The comparison is with row j's old interval [j, u(j)]. This is allowed by (a), because per depends only on the multiset. Without (M2′), that is if growth were required row by row, many more permutations would be left with no move, and Section 3 would fail. Since S_n is finite, repeating moves from any u ends at a permutation t where no move applies, with #[id, u] ≤ #[id, t].

### 3. Permutations where no move applies

Let t be such a permutation, with up-rows U, down-rows D and fixed rows F.

* No (M2′): there is no i < j with i ∈ D ∪ F and j ∈ U ∪ F. So F has at most one element, and every row of U ∪ F comes before every row of D ∪ F.
* No (M2): for i ∈ U ∪ F before j ∈ D ∪ F, we always have i ≤ t(i) and t(j) ≤ j. So t(i) > t(j): every value on U ∪ F is larger than every value on D ∪ F.
* No (M1), (M1′): t is increasing on U and on D.

If F is empty, then U = {1, …, p} and D = {p+1, …, n} with 1 ≤ p ≤ n − 1. So t maps U increasingly onto the top p values and D increasingly onto the bottom ones. That is the cyclic shift r_k(i) = i + k (mod n, in {1, …, n}) with k = n − p.

If F = {f}, then U = {1, …, f−1} and D = {f+1, …, n}, and the f − 1 values on U are exactly the n − f values above f. So n = 2f − 1 is odd, and t = σ_n: σ_n(i) = f + i for i < f, σ_n(f) = f, and σ_n(f + i) = i.

(A computer search agrees for n ≤ 9: `scripts/term.py`.)

### 4. The cyclic shifts climb to w_n

Put a = n − k and b = k. The board of r_k consists of the intervals

  X_i = [i, i + b] (1 ≤ i ≤ a)  and  Y_t = [t, t + a] (1 ≤ t ≤ b).

Reversing positions and values (i ↦ n+1−i on both sides) maps the board of r_k onto that of r_{n−k}, so #[id, r_k] = #[id, r_{n−k}].

**Claim.** If a ≥ b + 2, then #[id, r_k] ≤ #[id, r_{k+1}].

Perform b uncrossings, one for each t = 1, …, b. **Step t** takes the pair

  Y_t = [t, t+a]  (this is [p, s] with p = t, s = t + a)  and  X_{t+1} = [t+1, t+1+b]  (this is [q, r] with q = t + 1, r = t + 1 + b).

The nesting is strict: p = t < t + 1 = q, and r = t + 1 + b < t + a = s because a ≥ b + 2. Also q ≤ r. So (c) applies, and Step t replaces the pair by

  [p, r] = [t, t+b+1]  and  [q, s] = [t+1, t+a].

Step t uses only Y_t and X_{t+1}. The rows used in different steps are different: Y_1, …, Y_b and X_2, …, X_{b+1}, where b + 1 ≤ a. So the steps do not interfere, and each is applied to intervals of the original board. After all b steps the family is

  [1, b+1] (= X_1, untouched),  [t, t+b+1] (1 ≤ t ≤ b),  [t+1, t+a] (1 ≤ t ≤ b),  X_i = [i, i+b] (b+2 ≤ i ≤ a, untouched).

That is 1 + b + b + (a − b − 1) = a + b = n intervals.

The board of r_{k+1} (a' = a − 1 up-rows, b' = b + 1 down-rows) is X'_i = [i, i+b+1] (1 ≤ i ≤ a−1) together with Y'_t = [t, t+a−1] (1 ≤ t ≤ b+1). Match the two families row by row:

* [t, t+b+1] = X'_t for 1 ≤ t ≤ b (this uses X'_1, …, X'_b; b ≤ a − 1);
* [t+1, t+a] = [t+1, (t+1)+a−1] = Y'_{t+1} for 1 ≤ t ≤ b (this uses Y'_2, …, Y'_{b+1});
* [1, b+1] ⊆ [1, a] = Y'_1, since b + 1 ≤ a;
* [i, i+b] ⊆ [i−1, i+b] = X'_{i−1} for b+2 ≤ i ≤ a (this uses X'_{b+1}, …, X'_{a−1}).

Each interval of r_{k+1}'s board is used exactly once.

*Example (n = 8, k = 2, so a = 6, b = 2).* The board of r_2 is X = [1,3], [2,4], [3,5], [4,6], [5,7], [6,8] and Y = [1,7], [2,8]. Step 1 uncrosses [1,7] ⊃ [2,4] into [1,4], [2,7]. Step 2 uncrosses [2,8] ⊃ [3,5] into [2,5], [3,8]. The result is [1,3], [1,4], [2,5], [2,7], [3,8], [4,6], [5,7], [6,8]. The board of r_3 (a' = 5, b' = 3) is X' = [1,4], [2,5], [3,6], [4,7], [5,8] and Y' = [1,6], [2,7], [3,8]. The matching: [1,4] = X'_1, [2,5] = X'_2, [2,7] = Y'_2, [3,8] = Y'_3, [1,3] ⊆ [1,6] = Y'_1, [4,6] ⊆ [3,6] = X'_3, [5,7] ⊆ [4,7] = X'_4 and [6,8] ⊆ [5,8] = X'_5. In numbers (`scripts/chk.py`): #[id, r_2] = 105, the uncrossed family gives 165, and #[id, r_3] = 392.

So (a), (b) and (c) give #[id, r_k] ≤ #[id, r_{k+1}].

Applying the claim for k = 1, 2, …, up to ⌊n/2⌋ − 1, and then using the symmetry, shows that every cyclic shift has #[id, r_k] ≤ #[id, r_{⌊n/2⌋}]. Also r_{⌊n/2⌋} = w_n, since both send i to i + ⌊n/2⌋ mod n.

### 5. The odd exception

Let n = 2m + 1. The board of σ_n consists of

  [i, i+m+1] (1 ≤ i ≤ m),  {m+1},  [t, t+m+1] (1 ≤ t ≤ m),

and the board of r_m = w_n consists of [i, i+m] (1 ≤ i ≤ m+1) and the same intervals [t, t+m+1] (1 ≤ t ≤ m).

Perform m uncrossings. Before Step j (j = 1, …, m) the family is

  [i, i+m] (1 ≤ i ≤ j−1),  [m+1, m+j],  [i, i+m+1] (j ≤ i ≤ m),  [t, t+m+1] (1 ≤ t ≤ m).

Before Step 1 this is the board of σ_n, because [m+1, m+1] = {m+1}.

**Step j** takes the pair

  [j, j+m+1]  (this is [p, s] with p = j, s = j + m + 1)  and  [m+1, m+j]  (this is [q, r] with q = m + 1, r = m + j).

The nesting is strict: p = j < m + 1 = q because j ≤ m, and r = m + j < m + j + 1 = s. Also q ≤ r because j ≥ 1. So (c) applies, and Step j replaces the pair by

  [p, r] = [j, j+m]  and  [q, s] = [m+1, m+j+1].

This is the family described above for j + 1.

After Step m the family is [i, i+m] (1 ≤ i ≤ m), [m+1, 2m+1] and the untouched intervals [t, t+m+1] (1 ≤ t ≤ m). The board of r_m = w_n (a = m + 1 up-rows, b = m down-rows) is X_i = [i, i+m] for 1 ≤ i ≤ m+1, where X_{m+1} = [m+1, 2m+1], together with Y_t = [t, t+m+1] for 1 ≤ t ≤ m. The two families are equal, so #[id, σ_n] ≤ #[id, w_n].

*Example (n = 5, m = 2).* σ_5 = 45312 has board [1,4], [2,5], {3}, [1,4], [2,5]. Step 1 uncrosses [1,4] ⊃ [3,3] into [1,3], [3,4]. Step 2 uncrosses [2,5] ⊃ [3,4] into [2,4], [3,5]. The result is [1,3], [2,4], [3,5], [1,4], [2,5]: the board of w_5 = 34512. The counts are 8 ≤ 17.

### 6. Conclusion

Every u reaches, by moves that do not decrease #[id, u], a cyclic shift or σ_n (Sections 2 and 3). Each of these has at most #[id, w_n] (Sections 4 and 5). ∎

## Computer checks

* `scripts/s.c`: maximum of #[id, u] over all of S_n and the list of maximisers, n ≤ 10. The maxima are 1, 2, 3, 8, 17, 56, 155, 608, 2073, 9440: the values #[id, w_n].
* `scripts/term.py`: the permutations where no move applies, n ≤ 9. These are exactly the cyclic shifts and σ_n.
* `scripts/chk.py`: the three boards of Section 4 (r_k, the uncrossed family, r_{k+1}) and the two of Section 5, for n ≤ 13. The counts are ordered as claimed, in every case strictly.

## Earlier work

The paper is arXiv:1304.5798 (math.CO), a single version (v1, 21 April 2013), with no journal version. None of Zara's later papers (arXiv author list, OpenAlex) returns to the question. Zara's paper has no citing works in OpenAlex. Searches found no other treatment of the question: OpenAlex title and topic-word searches, GitHub issues, code and READMEs for the arXiv id and for "Zara" with "Genocchi", Z. He's preprint index, isitsolved/journal, the Left to Solve and kolinhuang lists, MathNotSlop and other public claim lists. OEIS A099960 cites the paper only for the value of #[id, w_n].

## Lean

The theorem is proved in full in Lean 4 (Mathlib v4.36.0). The proof is in `lean/`, a self-contained Lake project (`lake exe cache get`, then `lake build`). `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`: no `sorry`, no `native_decide`.

* `lean/ZaraL1/Zara.lean` (749 lines). Headline `Zara.zara_conjecture`: for every `n` and `u : Equiv.Perm (Fin n)`, the number of permutations `v` with `min i (u i) ≤ v i ≤ max i (u i)` for all `i` is at most the same number for `w n`. Here `w n` is Zara's w_n written with positions and values 0, …, n−1: i ↦ i + ⌊n/2⌋, minus n if that is ≥ n. This is Zara's definition for both even and odd n, shifted down by one. `Zara.seg_iff` proves that this interval condition is the same as the distance condition D(id, v) + D(v, u) = D(id, u), as the paper states.
* The steps of the proof map to Lean as follows. Facts (a), (b), (c) are `cnt_reindex`, `cnt_mono`, `cnt_uncross`. The moves of Section 2 are `move`, with the potential `P = L1·(n³+1) + S`, where `S = Σ i·u(i)` takes the place of −inv. Section 3 is `stuck_board`. Section 4 is `stage`, `rho` (the row matching), `chain`, `rot_sym` (reversal) and `rot_le`. Section 5 is `sig_le`. Everything is combined in `seg_le`.
* `lean/ZaraL1/ZaraCheck.lean`: the kernel (`decide +kernel`) checks #[id, w_4] = 8 and #[id, w_5] = 17, the values in Zara's table.

The Genocchi value of #[id, w_n] (Zara's theorem) is not formalised. The uniqueness of the maximiser is not claimed.
