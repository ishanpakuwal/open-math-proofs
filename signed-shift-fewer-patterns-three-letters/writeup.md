# Signed shifts with three or four letters: the k-shift has the most patterns except for the negative shift

**AI-assisted proof (Claude)**

## The question

For a signature σ = σ₀σ₁…σ_{k−1} ∈ {+,−}^k, the signed shift Σ_σ acts on infinite words over {0,…,k−1} with the order in which the letters with σ_j = − reverse the comparison of what follows (Amigó; Archer–Elizalde). Allow_n(Σ_σ) is the set of order patterns of length n realised by n consecutive shifts of some word. Σ_k = Σ_{+^k} is the k-shift and Σ_{−k} = Σ_{−^k} is the negative k-shift.

Archer (arXiv 1506.03464, DAM 2016, Conjecture 3.11), restated by Elizalde and Moore (arXiv 1711.05213, DAM 277 (2020), Conjecture 7.4, "remains open for k ≥ 3"):

> For any n ≥ 3 and any σ ∈ {+,−}^k with σ ≠ −^k, |Allow_n(Σ_σ)| ≤ |Allow_n(Σ_k)| ≤ |Allow_n(Σ_{−k})|.

The right-hand inequality is proved for all k in the companion result, [negative-shift-more-patterns-than-shift](../negative-shift-more-patterns-than-shift/writeup.md). This note proves the left-hand inequality for k = 3 and k = 4 and every n, and for every k once n ≥ k(2 ln k + 8). Together with the companion result, the conjecture holds for k = 3 and k = 4. It was known for k = 2 (Elizalde–Moore, §7).

## Result

**Theorem 1 (k = 3).** For every n ≥ 3 and every σ ∈ {+,−}³ other than +++ and −−−, |Allow_n(Σ_σ)| ≤ |Allow_n(Σ_3)|. For n ≥ 5 the inequality is strict.

**Theorem 2 (every k, large n).** Let k ≥ 3 and n − 1 ≥ k·ln(9(n+k)), which holds in particular for all n ≥ k(2 ln k + 8). Then |Allow_n(Σ_σ)| ≤ |Allow_n(Σ_k)| for every non-constant σ ∈ {+,−}^k.

**Theorem 3 (k = 4).** For every n ≥ 3 and every non-constant σ ∈ {+,−}⁴, |Allow_n(Σ_σ)| ≤ |Allow_n(Σ_4)|. The cases n ≤ 11 rest on a computer count of all of S_n (scripts/allowed.c); n ≥ 12 is proved.

With the companion result, Conjecture 7.4 holds for k = 3 and k = 4. Strictness in Theorem 1: it is computed for 5 ≤ n ≤ 9, and for n ≥ 8 it follows from the proof, because (★) holds strictly there (exactly for 8 ≤ n ≤ 200, and analytically for n ≥ 10). The counts for n = 8 are 6211 (++−, −++), 3736 (+−+), 4042 (−+−), 6132 (+−−, −−+) against 9528. The proof of Theorem 1 is Steps 1–4 below. Theorems 2 and 3 are in the section "Larger k".

## What is used from Elizalde–Moore (1711.05213)

- The map π ↦ π̂⋆ to marked cycles and **σ-segmentations** E = (e₀,…,e_k) of π̂⋆ (Definition 3.1, conditions (a)–(f)); each defines a **prefix** ζ = z₁…z_{n−1} with z_i = j when e_j < π_i ≤ e_{j+1}. Different segmentations of the same π̂⋆ define different prefixes (stated after Definition 3.1).
- The indices x, y and words p = z[x,n−1], q = z[y,n−1] with π_x = π_n + 1, π_y = π_n − 1 (Definition 3.4). A segmentation is **invalid** if π_n ∉ {1,n} and p = q² or q = p² (Definition 3.5), otherwise valid.
- **Theorem 3.6.** π ∈ Allow(Σ_σ) if and only if π̂⋆ has a valid σ-segmentation.
- **Lemma 3.10.** For i, j < n with π_i < π_j: either z_i < z_j, or z_i = z_j and π_{j+1} − π_{i+1} has the sign σ_{z_i}.
- **Theorem 4.7.** I_n(Σ_σ), the number of pairs (π, E) with E a valid σ-segmentation, is a(n,k) + (k−2)k^{n−2} if σ₀ = σ_{k−1} = +, a(n,k) + (k−1)k^{n−2} if σ₀ ≠ σ_{k−1}, and a(n,k) + (k²−2)k^{n−3} if σ₀ = σ_{k−1} = −. Here a(n,k) = Σ_{i=1}^{n−1} k^{n−1−i} ψ_k(i) and ψ_k(i) = Σ_{d|i} μ(d) k^{i/d} is the number of primitive words of length i.
- **Theorem 6.9** (Elizalde 2009). Σ_{j=2}^k C(n+k−j−1, k−j) b′(n,j) = a(n,k) + (k−2)k^{n−2}, where b′(n,j) is the number of π ∈ S_n first realised by Σ_j. With k = 2 and k = 3 this gives

  **(0)** |Allow_n(Σ_3)| = b′(n,2) + b′(n,3) = a(n,3) + 3^{n−2} − (n−1)·a(n,2).

## Step 1: segmentations are splittings of a word

Let v be π̂⋆ with the ⋆ deleted, a word of N = n−1 distinct values. A **σ-splitting** of v is a sequence of cuts 0 = c₀ ≤ c₁ ≤ … ≤ c_k = N such that block t (the letters in positions c_t+1,…,c_{t+1}) is increasing if σ_t = + and decreasing if σ_t = −. Blocks may be empty.

Sending e_t to c_t = the number of letters of v in positions ≤ e_t of π̂⋆ is a bijection from the sequences satisfying (a) and (f) to the σ-splittings of v. Indeed, the only freedom lost is a bar placed just before or just after the ⋆, and (f) forbids the second choice for inner bars. Under this bijection the remaining conditions become:

- (b) if σ₀ = + and π ends in 21, then c₁ = 0 (the ⋆ is at position 1);
- (c) if σ_{k−1} = + and π ends in (n−1)n, then c_{k−1} = N (the ⋆ is at position n);
- (d), (e) if σ₀ = σ_{k−1} = − and π ends in (n−1)1n or 2n1, then c₁ = 0 or c_{k−1} = N.

So each condition asks that the first block, or the last block, or one of the two, be empty.

## Step 2: almost every pattern has at least two segmentations

**Lemma A.** Let τ ∈ {+,−}^m with m ≥ 2 be non-constant, and let w be a word of length N ≥ 1 with a τ-splitting. Then w has at least two τ-splittings.

*Proof.* If some block is empty and a neighbouring block is not, move the nearest end letter of the neighbour into the empty block. A block with one letter is monotone, and a monotone block stays monotone when an end letter is removed. Otherwise every block is non-empty, since N ≥ 1. Take t with τ_{t−1} ≠ τ_t, say τ_{t−1} = + and τ_t = −. Let α be the last letter of block t−1 and β the first letter of block t. If α > β, move α into block t (it becomes its first and largest letter). If α < β, move β into block t−1 (it becomes its last and largest letter). The case τ_{t−1} = − and τ_t = + is the mirror image. In each case the cuts change, so the splitting is new. ∎

**Lemma B.** Let k = 3 and σ ∉ {+++, −−−}. Every π whose π̂⋆ has a σ-segmentation has at least two, except when σ ∈ {+−−, −−+}. In those two cases at most n permutations π have exactly one.

*Proof.* Take a segmentation, as a splitting of v (Step 1). If a condition of Step 1 applies, choose one empty end block that it requires (one that is empty in the given splitting) and **freeze** it. Apply Lemma A to the other blocks, with signature σ′ equal to σ minus the frozen blocks. The new splitting keeps the frozen block empty, so it satisfies every condition of Step 1. Conditions (b) and (c) cannot apply together for n ≥ 3 (π_n = 1 and π_n = n), and (d), (e) need σ₀ = − while (b) needs σ₀ = +. So σ′ is σ itself, or σ minus one end. The only cases with σ′ constant are (b) with σ = +−− and (c) with σ = −−+.

Take σ = +−− with π ending in 21; then π̂⋆ starts ⋆1, so v starts with 1. The first block is frozen empty. Block 1 is not empty: otherwise block 2 would be all of v, which starts with its smallest letter 1 and has length n−1 ≥ 2, so it is not decreasing. So block 1 is decreasing and starts with 1, hence it is exactly (1), and block 2 is the rest, which must be decreasing. So such π has exactly one segmentation exactly when v is 1 followed by its other letters in decreasing order. Then v is fixed by its missing value, and π by v, so there are at most n such π. The case −−+ is the reverse-complement (Elizalde–Moore, after Example 3.2). ∎

(Computed: for σ ∈ {+−−, −−+} there is exactly one such π for each n ≤ 8; for the other four signatures there is none.)

Let T_σ(n) be the number of pairs (π, E) with E any σ-segmentation, and W_σ(n) the number of π having at least one. Lemma B gives **2W_σ(n) ≤ T_σ(n) + n**.

## Step 3: counting the invalid segmentations

**Lemma C.** Fix a type (p = q² or q = p²) and a length c. An invalid segmentation (π, E) of that type with |q| = c (resp. |p| = c) is determined by its prefix ζ.

*Proof.* Take the type p = q², the other being symmetric. Then y = n−c, x = n−2c, z[n−c,n−1] = q, and π_{n−c} = π_n − 1 < π_n < π_n + 1 = π_{n−2c}. Put W_i = z[i,n−1]·q^∞ for i ≤ n (so W_n = q^∞ = W_{n−c}).

Suppose (π, E) and (π′, E′) have the same ζ and π ≠ π′. Call a pair of indices **discordant** if π and π′ order it differently. There is a discordant pair. Two moves keep a pair discordant:

- (push) if i, j < n, then z_i = z_j by Lemma 3.10(a), and then (i+1, j+1) is discordant by Lemma 3.10(b), since the sign σ_{z_i} is the same for π and π′;
- (swap) if (n, m) is discordant with m ≠ n−c, then so is (n−c, m), because π_n and π_{n−c} are adjacent values, so π_m < π_n ⟺ π_m < π_{n−c}, and the same holds for π′.

*Case W_i ≠ W_j.* Let δ be the first position where W_i and W_j differ. A push lowers δ by 1. A swap keeps δ, because W_{n−c} = W_n, and it is allowed because W_m ≠ W_n = W_{n−c} forces m ≠ n−c. After a swap both indices are below n, so the next move is a push. So δ reaches 0 with both indices below n, which means z_i ≠ z_j, contradicting Lemma 3.10(a).

*Case W_i = W_j* (i < j). Pushes keep this equality and reach a pair (i′, n) with z[i′,n−1]·q^∞ = q^∞. Since q is primitive (Lemma 3.12 and the remark after it: in this type q is primitive), n − i′ = sc for some s ≥ 1. For s = 1 and s = 2 the pair is (n−c, n) or (n−2c, n), whose order is the same in π and π′, a contradiction. For s ≥ 3, swap to (n−sc, n−c) and push c times to (n−(s−1)c, n), and finish by induction on s.

So π = π′, and then E = E′ because different segmentations of π̂⋆ give different prefixes. ∎

The prefix of an invalid segmentation of either type with length c ends with a square qq (or pp) of a primitive word of length c, and 1 ≤ c ≤ (n−1)/2. There are at most 3^{n−1−2c} ψ₃(c) such words for each c. So the number of invalid pairs is at most

**Θ(n) = 2 Σ_{c=1}^{⌊(n−1)/2⌋} 3^{n−1−2c} ψ₃(c),**

and T_σ(n) ≤ I_n(Σ_σ) + Θ(n). (This is the count that Elizalde–Moore use for the tent map in the proof of their Theorem 7.1. Lemma C supplies the injectivity that the count needs.)

## Step 4: the inequality

By Theorem 3.6, |Allow_n(Σ_σ)| ≤ W_σ(n). By Steps 2 and 3 and Theorem 4.7, where the largest value of I_n(Σ_σ) over the six signatures is a(n,3) + 7·3^{n−3}:

2|Allow_n(Σ_σ)| ≤ a(n,3) + 7·3^{n−3} + Θ(n) + n.

By (0), 2|Allow_n(Σ_3)| = 2a(n,3) + 6·3^{n−3} − 2(n−1)a(n,2). So it suffices that

**(★)** a(n,3) ≥ 3^{n−3} + 2(n−1)·a(n,2) + Θ(n) + n.

For n ≥ 10 this follows from crude bounds:

- ψ₃(i) ≥ 3^i − Σ_{j ≤ i/2} 3^j ≥ 3^i − (3/2)·3^{i/2}, so a(n,3) ≥ (n−1)3^{n−1} − (3/2)·3^{n−1}/(√3−1) ≥ (n − 3.05)·3^{n−1};
- ψ_k(c) ≤ k^c gives a(n,2) ≤ (n−1)2^{n−1} and Θ(n) ≤ 2Σ_{c≥1} 3^{n−1−c} = 3^{n−1}.

So (★) holds when (n − 4.17)·3^{n−1} ≥ 2(n−1)²·2^{n−1} + n, that is, when (n−4.17)(3/2)^{n−1} ≥ 2(n−1)² + 1. This is true at n = 10 (224.0 ≥ 163). Going from n to n+1 the left side grows by a factor of at least 1.5, and the right side by a factor of at most (n/(n−1))² ≤ 1.24, since (2n²+1)(n−1)² ≤ n²(2(n−1)²+1). For 8 ≤ n ≤ 200, (★) in its exact form (with the exact I_n) is checked in scripts/check.py.

For 3 ≤ n ≤ 7 (and again for n = 8), the inequality is checked directly. The script counts Allow_n(Σ_σ) through Theorem 3.6, for all six signatures. The counts agree with a direct enumeration of patterns of words for n ≤ 7 (scripts/words.c). ∎

## Checks (scripts/check.py, n ≤ 9; log in scripts/check9.log)

For every n ≤ 9 and all six signatures, the script confirms:

- The number of valid pairs equals Theorem 4.7's I_n(Σ_σ), so the implementation of Definitions 3.1–3.5 agrees with the paper.
- Lemma C's map (π, E) ↦ (ζ, type, c) is injective on invalid pairs, and the number of invalid pairs is ≤ Θ(n). (Without the type and c the prefix alone is not injective: most invalid prefixes come from two pairs.)
- There are at most n patterns with exactly one segmentation, and 2W_σ(n) ≤ T_σ(n) + n.
- |Allow_n(Σ_σ)| ≤ |Allow_n(Σ_3)|.

Also (computed, not needed): n = 9 gives 22511, 12806, 22318, 13700 against 36834.

## Larger k

Steps 1–3 do not use k = 3, except in the list of exceptions and in the numbers.

- **Lemma B for every k ≥ 3.** If σ is not constant, every π with a σ-segmentation has at least two, except possibly when σ = +−^{k−1} and (b) applies, or σ = −^{k−1}+ and (c) applies. The argument is the same: freezing one end block leaves σ′ = σ or σ minus one end. Under (d), (e) a constant σ′ would force σ = −^k. In the exceptional case, π ends in 21 and v starts with 1. The block holding the letter 1 is decreasing and starts with its smallest letter, so it is (1) alone, and v = 1·w, where w splits into at most k−2 decreasing blocks. Assigning each of the n−2 letters of w to a block fixes w, and the missing value fixes the letter set. So at most X_k(n) = n(k−2)^{n−2} permutations have exactly one segmentation.
- **Lemma C** is unchanged, so the number of invalid pairs is at most Θ_k(n) = 2Σ_{c=1}^{⌊(n−1)/2⌋} k^{n−1−2c} ψ_k(c).
- The largest value of I_n(Σ_σ) in Theorem 4.7 is a(n,k) + (k−1)k^{n−2}.

So 2|Allow_n(Σ_σ)| ≤ a(n,k) + (k−1)k^{n−2} + Θ_k(n) + X_k(n). By Theorem 6.9, 2|Allow_n(Σ_k)| = 2Σ_{j=2}^k b′(n,j) ≥ 2a(n,k) + 2(k−2)k^{n−2} − 2Σ_{j=2}^{k−1} C(n+k−j−1, k−j) b′(n,j). Hence the left inequality holds at (n,k) whenever

**(G)** a(n,k) + (k−1)k^{n−2} + Θ_k(n) + X_k(n) ≤ 2|Allow_n(Σ_k)|, with |Allow_n(Σ_k)| from Theorem 6.9,

and in particular whenever

**(S)** a(n,k) + (k−3)k^{n−2} ≥ Θ_k(n) + X_k(n) + 2Σ_{j=2}^{k−1} C(n+k−j−1, k−j)·b′(n,j).

**Theorem 2.** Let k ≥ 3 and n − 1 ≥ k·ln(9(n+k)). Then |Allow_n(Σ_σ)| ≤ |Allow_n(Σ_k)| for every non-constant σ ∈ {+,−}^k. This holds in particular for all n ≥ k(2 ln k + 8).

*Proof.* Put q = (n+k)e^{−(n−1)/k}, so the hypothesis says q ≤ 1/9. Divide (S) by k^{n−1}.

- As for k = 3, ψ_k(i) ≥ k^i − (k/(k−1))k^{i/2}, so a(n,k) ≥ (n−1)k^{n−1} − k^{n−1}·k/((k−1)(√k−1)) ≥ (n−3.05)k^{n−1}.
- Θ_k(n) ≤ 2k^{n−1}/(k−1) ≤ k^{n−1}.
- X_k(n) ≤ n k^{n−2} e^{−2(n−2)/k} ≤ 0.01·k^{n−1}, using e^{−(n−1)/k} ≤ 1/(9(n+k)).
- b′(n,j) ≤ |Allow_n(Σ_j)| ≤ I_n(Σ_j) = a(n,j) + (j−2)j^{n−2} ≤ n j^{n−1}, and C(n+m−1, m) ≤ (n+k)^m for m = k−j ≤ k−2. So 2Σ_j C(…)b′(n,j) ≤ 2n k^{n−1} Σ_{m≥1} (n+k)^m (1−m/k)^{n−1} ≤ 2n k^{n−1} Σ_{m≥1} q^m ≤ 2n k^{n−1} q/(1−q) ≤ (n/4)k^{n−1}.

So (S) holds once n − 3.05 ≥ 1.01 + n/4, that is n ≥ 6, and the hypothesis forces n ≥ 17.

For the last claim, let n ≥ k(2 ln k + 8) and x = ln k ≥ 1.09. At n₀ = k(2x + 8) we have n₀ + k = k(2x + 9), so n₀ − 1 − k·ln(9(n₀+k)) = k[x + 8 − ln 9 − ln(2x + 9)] − 1 ≥ k[x + 5.80 − ln(2x + 9)] − 1. The bracket is increasing in x and equals 4.47 at x = 1.09, so this is positive. Going from n to n+1, the left side n − 1 grows by 1 and k·ln(9(n+k)) grows by k·ln(1 + 1/(n+k)) < 1, so the hypothesis holds for all n ≥ n₀ (and for the integer ⌈n₀⌉). ∎

**Theorem 3 (k = 4, every n).** For every n ≥ 3 and every non-constant σ ∈ {+,−}⁴, |Allow_n(Σ_σ)| ≤ |Allow_n(Σ_4)|. With the companion result, Conjecture 7.4 therefore holds for k = 4 as well.

*Proof.* For n ≥ 23 the hypothesis of Theorem 2 holds (22 ≥ 4 ln 243 = 21.97). For 12 ≤ n ≤ 23, (G) is checked exactly (scripts/check_k.py). For 3 ≤ n ≤ 11, all 14 non-constant signatures are counted directly through Theorem 3.6 (scripts/allowed.c, all of S_n; log scripts/k4_counts.log). The program's count for ++++ agrees with Theorem 6.9 for every n ≤ 11, and its counts for k = 3 agree with check.py. The largest mixed count is always +++− (or −+++), for example 3,388,947 against 5,258,166 at n = 11. ∎

For k = 5, (G) holds for 16 ≤ n < 30 (checked) and Theorem 2 covers n ≥ 30, so k = 5 is settled for n ≥ 16. The cases n ≤ 15 would need a count of S_15, which is out of reach here. In general (G) first holds near n ≈ 5k. For k large compared with n/log n the halving argument cannot work, because |Allow_n(Σ_k)| is then far from a(n,k).

## Lean

Status: **not complete**, because three theorems and one lemma of Elizalde–Moore are cited. Everything else in Theorem 1 for n ≥ 8 is checked. The Lean files are in lean/SL/: 1,817 lines, Lean 4.36.0 with Mathlib v4.36.0, standard axioms only, no `sorry` and no `native_decide`. To build, run `lake exe cache get; lake build` in lean/.

**Headline.** `SL.left_half_k3_concrete` (Final.lean). For n ≥ 8 and every non-constant σ ∈ {+,−}³, #`AllowSeg n 3 σ` ≤ #`AllowSeg n 3 (+++)`. `AllowSeg n k σ` is the set of π ∈ S_n such that π̂⋆ has a valid σ-segmentation. The definitions are written out from the paper (Conc.lean):
- `permsF`: all permutations of 1..n.
- `IsSeg`: Definition 3.1, conditions (a)–(f). Condition (a) is read pairwise on the entries of π̂⋆ other than ⋆, and conditions (b)–(e) use the paper's equivalent forms in terms of π.
- `Z`: the prefix.
- `PowSq` and `Invalid`: Definitions 3.4 and 3.5.

**Cited, as named hypotheses of the headline:**
- `Thm47`: Theorem 4.7 for k = 3, the exact number of (π, valid segmentation) pairs in each of the three cases.
- `Thm69`: Theorem 6.9 with Theorem 3.6 for the 3-shift, i.e. #`AllowSeg n 3 (+++)` = a(n,3) + 3^{n−2} − (n−1)a(n,2).
- `Lemma311`: if p = q² then q is primitive, and if q = p² then p is primitive. This follows from Lemma 3.11 applied to p and to q.
- Theorem 3.6 is what makes `AllowSeg n 3 σ` equal to Allow_n(Σ_σ).

**Proved from the definitions:**
- `L310_of_seg`: Lemma 3.10.
- `inv_le` (Conc.lean, every k): at most Θ′_k(n) = 2Σ_{1≤c≤(n−1)/2} k^{n−1−c} invalid pairs. The invalid pairs map injectively to (c, type, first n−1−c letters of the prefix). Injectivity is Lemma C (`SL.lemmaC`, LemC.lean), applied directly for p = q² and to the complement for q = p², with `perm_eq_of_order` to recover π and `E_eq` to recover E from π and the prefix.
- `two_segs` (Two.lean, every k ≥ 2 and n ≥ 3, σ non-constant): a pattern with a σ-segmentation, outside the exceptional set `Xcond`, has at least two σ-segmentations. This is Step 1 (deleting ⋆ turns segmentations into splittings and conditions (b)–(e) into frozen end blocks, `seg_split`, `split_seg`) followed by Lemma A or Lemma B (`SL.lemmaA`, `SL.lemmaB`).
- `Xset_card` (Final.lean, k = 3): at most one exceptional pattern has a segmentation. Comparisons are pushed forward through the decreasing block until they reach the two fixed entries.
- `SL.star` (Star.lean): the inequality (★) for n ≥ 8, with Θ′ in place of Θ.
- `count_two` and `left_half_k3` (Main.lean): the counting of Step 4.

**Not in Lean:** the cases n ≤ 7 of Theorem 1 (a direct count by scripts/check.py), strictness, Theorem 2, and Theorem 3 (for k = 4 the cases n ≤ 11 are a computer count).

## Earlier claims

We found no earlier proof. The conjecture was searched on 1 Jan 2027 for the companion result and again for this half: GitHub issues, code and READMEs, claimant collections, OpenAlex citers of Archer's paper, of the FPSAC 2017 abstract and of Elizalde–Moore, and Elizalde's publication list. The journal version of Elizalde–Moore (Discrete Appl. Math. 277, 2020), read from Section 7 on, still says the conjecture "remains open for k ≥ 3". The only recent citer is an SSRN preprint on formalising Bandt–Pompe theory in Lean. Not read: Katherine Moore's Dartmouth PhD thesis (2018), of which only the abstract was available; the abstract does not mention the comparison.

## Files

- lean/: Lake project (lakefile.toml, lean-toolchain, SL/LemA.lean, LemB.lean, LemC.lean, Star.lean, Main.lean, Conc.lean, Two.lean, Final.lean); see the section Lean.

- scripts/check.py: segmentations, validity, the counts of Steps 2–4 for n ≤ 8 (argument NMAX), and (★) exactly for 8 ≤ n ≤ 200. Run with `python3 -I check.py 8` (needs sympy).
- scripts/f.py: a(n,k), ψ_k and the paper's formulas.
- scripts/words.c: patterns of words for any signature (`gcc -O2 words.c -o words; ./words n L sig`, e.g. `./words 7 9 +--`).
