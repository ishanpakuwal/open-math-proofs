# The bounced strip decomposition realizes the m-Tamari lattice (Kallipoliti–Mühle, Conjecture 3.28)

**AI-assisted proof (Claude)**

## The question

M. Kallipoliti and H. Mühle, *The m-cover posets and their applications*, Adv. in Appl. Math. 69 (2015) 65–108, arXiv:1312.2520, end of Section 3. For an m-Dyck path p of length (m+1)n with height sequence (h_1, …, h_{mn}), the strip decomposition is δ(p) = (q_1, …, q_m), where q_i is the Dyck path with height sequence (h_i, h_{i+m}, h_{i+2m}, …). The bouncing map is

β = β_{m−1,m} ∘ ⋯ ∘ β_{2,3} ∘ β_{1,m} ∘ ⋯ ∘ β_{1,3} ∘ β_{1,2} (acting from the left),

where β_{i,j} replaces (q_i, q_j) by (q_i ∧ q_j, q_i ∨ q_j) in the Tamari lattice T_n. Put ζ = β ∘ δ.

> **Conjecture 3.28.** The posets (D_n^{(m)}, ≤rot) and (ζ(D_n^{(m)}), ≤rot) are isomorphic.

Here the second poset carries the componentwise rotation (Tamari) order on m-tuples. The authors checked it by computer for n ≤ 5, m ≤ 7 and for n = 6, m ≤ 4. An earlier version (H. Mühle, *The strip-decomposition of m-Dyck paths*, arXiv:1308.4804, since withdrawn) proved it for n ≤ 3.

## Result

**Theorem.** For all m, n ≥ 1, ζ is an order isomorphism from (D_n^{(m)}, ≤rot) onto (ζ(D_n^{(m)}), componentwise ≤rot). In particular Conjecture 3.28 holds, in its natural strong form: the isomorphism is ζ itself.

Moreover ζ has an explicit description, which is the heart of the proof (Proposition 3 below): the k-th bracket entry of the i-th component of ζ(p) is ⌈b_{k,m+1−i}/m⌉, where b_{k,1} > ⋯ > b_{k,m} are the bracket entries of the k-th block of north steps of p.

## Tools

**Bracket vectors (Huang–Tamari 1972).** For a Dyck word w of size N and its r-th north step, let br(w)_r be the number of north steps in the excursion of that step (the shortest factor starting at it that is a translated Dyck path). A vector v ∈ ℕ^N is a bracket vector iff, for every r, 1 ≤ v_r, r + v_r − 1 ≤ N, and for every s with r < s ≤ r + v_r − 1 we have s + v_s ≤ r + v_r (the excursion intervals [r, r+v_r−1] are laminar). The Tamari order on T_N is the componentwise order on bracket vectors, and the meet is the componentwise minimum (S. Huang and D. Tamari, J. Combin. Theory A 13 (1972) 7–13).

**m-Tamari inside T_{mn} (Bousquet-Mélou–Fusy–Préville-Ratelle, arXiv:1106.1498, Proposition 4).** Replacing every north step of an m-Dyck path by m north steps sends (D_n^{(m)}, ≤rot) isomorphically onto an upper ideal of T_{mn}. So for m-Dyck paths p, p′: p ≤rot p′ iff b(p) ≤ b(p′) componentwise, where b(p) ∈ ℕ^{mn} is the bracket vector of the inflated word. (The relation of Bergeron–Préville-Ratelle quoted in arXiv:1312.2520, (17), is this rotation; the script `check_rotation_vs_brackets.py` also confirms the equivalence directly from (17) for (m,n) = (1,4), (1,5), (2,3), (2,4), (3,4), (2,5).)

## Notation

Let p ∈ D_n^{(m)} with heights h_1 ≤ ⋯ ≤ h_{mn} and step sequence u_k = #{x : h_x < k}. In the inflated word, the north steps come in n blocks of m; write (k, j) for the j-th north step of block k and b_{k,j} for its bracket entry. Put f(x) = m·h_x − x, the level after the x-th east step (x ≥ 1), and

L_{k,j} = m(k−1) + (j−1) − u_k, the level just before step (k, j).

**Lemma 1.** Let τ_{k,j} be the first x > u_k with f(x) ≤ L_{k,j}. Then f(τ_{k,j}) = L_{k,j}, the excursion of (k,j) ends at the τ_{k,j}-th east step, and it consists of steps (k, j), …, (k, m) and of the whole blocks k+1, …, T_{k,j}, where T_{k,j} = h_{τ_{k,j}}. Hence b_{k,j} = m·t_{k,j} + (m − j + 1) with t_{k,j} = T_{k,j} − k, and t_{k,1} ≥ t_{k,2} ≥ ⋯ ≥ t_{k,m}.

*Proof.* After step (k, j) the word continues with north steps up to the (u_k+1)-th east step, so the level is ≥ L_{k,j} + 1 right before that east step. From then on east steps lower the level by 1 and north steps raise it, so the first east step at which the level is ≤ L_{k,j} brings it to exactly L_{k,j}, and that step closes the excursion. The excursion contains h_{τ} blocks' worth of north steps up to block T_{k,j} = h_τ; a factor that contains a north step of a block l > k contains the whole block l, because the excursion starts before block l and the m steps of a block are consecutive. Counting north steps gives b_{k,j} = m(T_{k,j} − k) + (m − j + 1). Monotonicity in j holds because excursions of later steps of the same block are nested inside earlier ones. ∎

**Lemma 2 (laminarity across blocks).** If k < l ≤ T_{k,j}, then T_{l,j′} ≤ T_{k,j} for every j′ ∈ {1, …, m}.

*Proof.* Step (l, j′) lies inside the excursion of (k, j) and starts after it, and excursions of a Dyck word are laminar, so the excursion of (l, j′) is contained in that of (k, j). ∎

**Corollary.** Let V(p) be the set of vectors v ∈ ℕ^n with v_k ∈ {t_{k,1}+1, …, t_{k,m}+1} for every k. Every v ∈ V(p) is a bracket vector of a Dyck path of size n, and V(p) is closed under componentwise min and max.

*Proof.* For v_k = t_{k,σ(k)}+1: v_k ≥ 1; k + v_k − 1 = T_{k,σ(k)} ≤ n; and if k < s ≤ k + v_k − 1 = T_{k,σ(k)}, Lemma 2 gives s + v_s − 1 = T_{s,σ(s)} ≤ T_{k,σ(k)}, i.e. s + v_s ≤ k + v_k. Closure under min and max is coordinatewise. ∎

## The strips

**Proposition 3 (strips).** For each k there is a bijection i ↦ j_k(i) of {1, …, m} such that br(q_i)_k = t_{k, j_k(i)} + 1 for all i.

*Proof.* q_i has heights g_y = h_{i+(y−1)m} (y = 1, …, n) and step sequence u^{(i)}_k = #{y : g_y < k} = #{x ≤ u_k : x ≡ i (mod m)}. Let x_0 = i + m·u^{(i)}_k be the first x > u_k with x ≡ i (mod m), and d = x_0 − u_k ∈ {1, …, m}. As i runs over 1, …, m, d runs over 1, …, m bijectively; put j = m + 1 − d.

By Lemma 1 for m = 1, the k-th north step of q_i is closed by the first y > u^{(i)}_k with g_y − y ≤ (k−1) − u^{(i)}_k, and br(q_i)_k = g_{y*} − k + 1. Write x = i + (y−1)m. Then y > u^{(i)}_k iff x > u_k with x ≡ i, and

g_y − y ≤ (k−1) − u^{(i)}_k ⟺ m h_x − x ≤ m(k−1) − x_0 + m = L_{k,j}.

So y* corresponds to the first x > u_k with x ≡ i (mod m) and f(x) ≤ L_{k,j}. Now f(x) ≡ −x (mod m) and L_{k,j} ≡ −x_0 ≡ −i (mod m), so the congruence says f(x) ≡ L_{k,j} (mod m), and the condition becomes f(x) ∈ {L_{k,j}, L_{k,j} − m, L_{k,j} − 2m, …}. By Lemma 1, the first x > u_k with f(x) ≤ L_{k,j} is τ_{k,j}, and there f(x) = L_{k,j} exactly, which is in the set. Hence x = τ_{k,j}, g_{y*} = T_{k,j} and br(q_i)_k = T_{k,j} − k + 1 = t_{k,j} + 1. ∎

So the bracket vectors of all m strips lie in V(p), and for each k the multiset {br(q_i)_k : i} is {t_{k,j} + 1 : j}.

## Bouncing is a coordinatewise sorting network

**Lemma 4.** If br(q), br(q′) ∈ V(p), then br(q ∧ q′) = min(br q, br q′) and br(q ∨ q′) = max(br q, br q′), both in V(p).

*Proof.* The meet is the componentwise min (Huang–Tamari). The componentwise max w is a bracket vector by the Corollary, and it is ≥ both; any common upper bound is ≥ both componentwise, hence ≥ w. So w is the join. ∎

By Proposition 3 and Lemma 4, by induction along (22) every intermediate tuple has all bracket vectors in V(p), and every β_{i,j} acts on bracket vectors as the comparator (x, y) ↦ (min(x,y), max(x,y)) applied in each coordinate separately. The order β_{1,2}, …, β_{1,m}, β_{2,3}, …, β_{m−1,m} is the selection-sort network, which sorts any input; as the comparators act independently per coordinate, the result in coordinate k is the multiset {t_{k,j}+1} in increasing order. Since t_{k,1} ≥ ⋯ ≥ t_{k,m}:

**Proposition 5.** br(ζ(p)_i)_k = t_{k, m+1−i} + 1 = ⌈b_{k,m+1−i}/m⌉ for all i, k.

## Proof of the Theorem

For p, p′ ∈ D_n^{(m)}, by Proposition 5 and the Huang–Tamari order on T_n,

ζ(p) ≤ ζ(p′) componentwise ⟺ t_{k,j}(p) ≤ t_{k,j}(p′) for all k, j ⟺ b(p) ≤ b(p′) componentwise ⟺ p ≤rot p′,

using b_{k,j} = m t_{k,j} + (m − j + 1) (Lemma 1) for the middle step and Bousquet-Mélou–Fusy–Préville-Ratelle Proposition 4 with Huang–Tamari for the last. Taking both directions shows ζ is injective, so ζ is an order isomorphism onto its image. ∎

## Remarks

- Remark 3.29 of the paper (β is not order-preserving from the dominance order on δ(D_n^{(m)})) is consistent with this: the argument uses that the strips come from one m-Dyck path (Lemma 2 needs the whole family {T_{k,j}}), not just the dominance relations between strips.
- The result gives a direct description of ζ(D_n^{(m)}) as an induced subposet of T_n^m: the tuples whose k-th coordinates are t_{k,m} + 1 ≤ ⋯ ≤ t_{k,1} + 1 for some m-Dyck path.

## Checks (computed)

[`scripts/check_zeta.py`](scripts/check_zeta.py) `m n` implements δ, the bouncing map with brute-force Tamari meets and joins, and compares orders. Results: ζ injective and an order isomorphism, Proposition 5 holds, and meet = min, join = max at every bouncing step, for (m, n) = (2,3), (2,4), (3,4), (2,5), (3,5), (2,6), (3,6), (4,5), (2,7). The last case (7,752 paths) is outside the paper's computer range. [`scripts/check_rotation_vs_brackets.py`](scripts/check_rotation_vs_brackets.py) compares the transitive closure of relation (17) with the bracket order.

## Earlier work

No earlier proof was found: GitHub issue, code and README searches for the arXiv ids 1312.2520 and 1308.4804 and for the terms "strip-decomposition", "bouncing map", "m-cover poset"; OpenAlex citers of the journal version and of the DMTCS extended abstract (doi 10.46298/dmtcs.2409); OpenAlex title searches (m-Tamari, m-cover posets); a web search of the wording; topic searches of public AI-proof collections. The later papers that cite the source and reuse the strip decomposition (arXiv:2104.01877, 2104.03085) do not state or settle the conjecture. The two-pair case n ≤ 3 is Mühle's (arXiv:1308.4804). The ingredients (bracket vectors, the T_{mn} embedding) are classical; ν-bracket vectors of Ceballos–Padrol–Sarmiento (EJC 27(1) P1.14) are related but do not treat the strip decomposition.

## Lean formalization

[`lean/MTamariStrip.lean`](lean/MTamariStrip.lean) (Lean 4.36, Mathlib; 1,162 lines, standard axioms only: propext, Classical.choice, Quot.sound; no sorry, no native_decide). It proves the whole statement from the paper's definitions and does not rely on the two cited facts:

- Paths are 0-indexed step sequences (u_0, …, u_{n−1}) with u monotone and u_k ≤ m·k, padded by 0 (`IsPath m n u`). Relation (17) is `Cover m n`, stated literally: the rotation at a position i ≥ 1 with u_{i−1} < u_i, with the primitive subsequence i..K given by (15)–(16) in ℤ, lowers u_i, …, u_K by 1. The rotation order is its reflexive-transitive closure. Dyck paths and the Tamari order are the case m = 1 (`Rot1`).
- Brackets: `T m n u c k`, the last block inside the excursion of north step c of block k, defined directly from u. **Theorem A** (`MT.rot_iff`): for m-paths, the rotation order equals the componentwise order on all T(c, k). Covers raise T (`cover_fwd`). If T(p) ≤ T(p′) and p ≠ p′, the least entry (k, c) with T(p) < T(p′) is followed by a block start, and the rotation there stays below p′ (`back`). Injectivity of T is `inj`. This covers both Huang–Tamari (m = 1) and the T_{mn} embedding.
- Strips: `height`, then `strip m n u r` is read off from the heights h_r, h_{r+m}, … (0-indexed; the paper's height h_k = max{j : u_j < k} equals the count used here because u is monotone). Proposition 3 is `strip_T`, with the bijection `cidx`.
- Meets and joins: β uses arbitrary functions `meet`, `join` that are greatest lower and least upper bounds for the Tamari rotation order (`IsMeet`, `IsJoin`). `tamari_lattice` proves such functions exist. `meet_T` and `join_T` show that on the vectors that occur these are coordinatewise min and max. This needs the realization lemma `realize_T`: every laminar vector is a bracket vector.
- Bouncing: `pairs m` lists (0,1), …, (0,m−1), (1,2), … in the order of (22), and `bounce` folds the β's in that order. Proposition 5 is `zeta_T`. It uses the fact that this selection network sorts (`net_sorted`), the threshold counts it preserves (`net_cnt`), and `sorted_eq`.
- **Headline** `MT.conjecture_3_28` (1 ≤ m; meet and join any glb/lub functions; p, p′ m-paths): p ≤rot p′ ⟺ for every r < m, ζ(p)_r ≤rot ζ(p′)_r in T_n. Also `MT.zeta_injective`. Together they make ζ an order isomorphism onto its image.

## Status

Proved, and fully checked in Lean from the paper's definitions (relation (17), strip decomposition, bouncing map (22)).
