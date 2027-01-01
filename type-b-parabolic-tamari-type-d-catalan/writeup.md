# The number of aligned elements of the type-B parabolic Tamari lattice TamB(0,1,…,1,2)

**AI-assisted proof (Claude)**

**Source.** W. Fang, H. Mühle, J.-C. Novelli, *Parabolic Tamari lattices in linear type B*, arXiv:2112.13400, Electron. J. Combin. 31 (2024) P1.65. The last sentence of Section 7 says: "computational evidence leads us to suggest that the cardinality of H_α(231), where α = (0,1,1,…,1,2) is a type-B composition of n, is given by the type-D Catalan number (3n−2)/n · C(2n−2, n−1)."

**Theorem.** For n ≥ 2 and α = (0,1,…,1,2),

  |H_α(231)| = C(2n,n) − C(2n−2,n−1) = (3n−2)/n · C(2n−2,n−1).

**Status.** Proved below, with a complete Lean proof (`lean/`, section "Lean" below; standard axioms only, no `native_decide`). Computer checks (`scripts/`): the count for n ≤ 6 from the paper's definitions, and each step of the proof (the set identity in Step 1, the shape of descents in Step 2, and the bijection in Step 3) for n ≤ 6.

**Companion result.** Conjecture 7.2 of the same paper (the cover enumerator for α = (t,1,…,1)) is proved, with a complete Lean proof, in [type-b-parabolic-tamari-cover-enumerator](../type-b-parabolic-tamari-cover-enumerator) (result 248). Its case t = 0 gives |B_n| = C(2n,n), used below.

**Earlier claims.** We found no earlier proof (search of 1 Jan 2027). We searched: extended web search; GitHub issue, code and README searches (arXiv id, "parabolic Tamari" "type B", "type-D Catalan" parabolic); OpenAlex, with the 7 works citing the journal version (none treats this count by title); Z. He's index; isitsolved; the claimant READMEs we track (MathNotSlop, s66lem and others).

---

## Setting (from the paper)

- π is a signed permutation of ±[n], π(−i) = −π(i), written by its window (π(1),…,π(n)). Values are ordered −n < … < −1 < 1 < … < n, and v⁺ is the next value (so (−1)⁺ = 1).
- For a split composition α, Part(α) cuts ±[n] into blocks: for α = (0,1,…,1,2) these are the singletons {i} for 1 ≤ |i| ≤ n−2, the block {n−1, n} and its mirror {−n, −(n−1)}. These blocks are the *regions*.
- **Lemma 5.2.** π ∈ H_α if and only if the long one-line notation increases on every block. For α = (0,1,…,1,2) this is π(n−1) < π(n).
- **Definition 5.15 and Prop. 5.16.** π ∈ H_α is aligned (lies in H_α(231)) if and only if it has no *split pattern*: positions −n ≤ i < j < k ≤ n in three different regions, with j > 0, π(i) = π(k)⁺ and π(i) < π(j).

Write B_n = H_(0,1,…,1)(231), the aligned elements of the ordinary type-B Tamari lattice. Here every region is a singleton. |B_n| = C(2n,n), the type-B Catalan number (the paper recalls its cover enumerator Σ_k C(n,k)² x^k; our Lean file for Conjecture 7.2 also proves this as the case t = 0).

## Step 1. H_α(231) = { π ∈ B_n : π(n−1) < π(n) }

Both sides lie in the set of π with π(n−1) < π(n). For such π, a split pattern for the fine regions is a split pattern for α unless two of its positions lie in the same α-region, that is, both in {n−1, n} or both in {−n, −(n−1)}.
- Both in {−n, −(n−1)}: they would have to be i and k (j > 0), but no position lies strictly between −n and −(n−1).
- Both in {n−1, n}: they are j = n−1 and k = n (nothing lies after n). Then π(i) = π(n)⁺ > π(n) > π(n−1) = π(j), so π(i) < π(j) fails.

So the two notions of pattern agree on H_α, which proves Step 1.

## Step 2. In B_n, a descent at n−1 has the form π(n−1) = π(n)⁺

Let π ∈ B_n with a = π(n−1) > b = π(n) (n ≥ 2), and let c = b⁺, so c ≤ a. If c ≠ a, then c = π(i) for a position i ∉ {n−1, n}, so i < n−1. Then (i, n−1, n) is a split pattern: j = n−1 > 0, π(i) = π(n)⁺, and π(i) = c < a = π(j). So c = a.

## Step 3. Descents at n−1 in B_n are in bijection with B_{n−1}

Let D_n = { π ∈ B_n : π(n−1) > π(n) }. For π ∈ D_n, let Φ(π) be the window with position n−1 deleted, with absolute values standardised to 1,…,n−1. In the long word this deletes a = π(n−1) and −a. Since a = b⁺ by Step 2, the deleted values are adjacent in the value order to b and to −b.

*Φ is a bijection from D_n to the signed permutations of n−1.* Conversely, given σ with last value v, insert a new value just above v (and its mirror just below −v), and put it at position n−1. If v > 0 the new value is v+1. If v = −m the new value is −m, and v becomes −(m+1). Both are legal for every v (even v = −1, which gives b = −2, a = −1). So a = b⁺ again, and the two maps are inverse.

*π has a pattern if and only if Φ(π) has one.* Successor relations among the surviving values are unchanged, except that in Φ(π) the successor of b is a⁺ (formerly the successor of a), and the successor of −(a⁺) is −b (formerly −a).
- *Pattern (i,j,k) of π ⇒ pattern of Φ(π).* If no index is ±(n−1), the same triple works. The index n−1 can only be k (i = n−1 leaves no room for j < k; j = n−1 forces k = n and π(i) = a, not < a). Then π(i) = a⁺ and i < j < n−1, and (i, j, n) is a pattern of Φ(π), because a⁺ is the successor of b there. (If a = −1, then a⁺ = 1 = −a sits at i = −(n−1), which is deleted; then (−n, j, n) is a pattern of Φ(π), since there the successor of b = −2 is −b = 2, and 2 < π(j) because π(j) > 1 and π(j) ≠ 2.) The index −(n−1) can only be i (j > 0, and k = −(n−1) would need j between −n and −(n−1)). Then π(k) = −(a⁺) and −a < π(j), and (−n, j, k) is a pattern of Φ(π): there −b is the successor of −(a⁺), and −b < π(j), since −b = (−a)⁺ ≤ π(j) and −b sits at a negative position.
- *Pattern of Φ(π) ⇒ pattern of π.* Read the triple in π (positions n−1 and −(n−1) of Φ(π) become n and −n). It stays a pattern unless it uses one of the two new successor relations. If σ(i) = a⁺ and σ(k) = b at the last position, then (i, j, n−1) is a pattern of π, since a⁺ = π(n−1)⁺ and j < n−1. If σ(i) = −b at position −n and σ(k) = −(a⁺), then (−(n−1), j, k) is a pattern of π, since −a = (−(a⁺))⁺ and −a < −b < π(j). When a = −1 (so b = −2), the two deleted values −1 and 1 are adjacent, and the successor of b in Φ(π) is −b itself. This is the only new relation that is both at once: σ(i) = −b at position −n and σ(k) = b at the last position. Then (−(n−1), j, n−1) is a pattern of π, since π(−(n−1)) = 1 = (−1)⁺ = π(n−1)⁺ and 1 < 2 = −b < π(j).

So Φ maps D_n bijectively onto B_{n−1}, and |D_n| = C(2n−2, n−1).

## Conclusion

By Steps 1 and 3, |H_α(231)| = |B_n| − |D_n| = C(2n,n) − C(2n−2,n−1). Since C(2n,n) = 2(2n−1)/n · C(2n−2,n−1), this equals (3n−2)/n · C(2n−2,n−1), the type-D Catalan number. ∎

**Data (not needed for the proof).** The cover enumerators c_α(x) (Lemma 4.2) for n = 2,…,6 are: 1+3x; 1+8x+5x²; 1+15x+27x²+7x³; 1+24x+84x²+64x³+9x⁴; 1+35x+200x²+300x³+125x⁴+11x⁵. These are not the type-D Narayana numbers (those are symmetric). The coefficient of x is n²−1, and the top coefficient is 2n−1.

## Lean

`lean/` is a self-contained Lake project (Lean 4.36, Mathlib v4.36.0; `lake exe cache get`, then `lake build`). It contains the files of the Conjecture 7.2 folder unchanged (`TB/A`, `Ar`, `Ar2`, `B`, `C`, `D`, `E`, `F`, `Cox`) and two new files, `TB/Dcat.lean` and `TB/DcatCheck.lean`. Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

Definitions, in `TB/Cox.lean` (shared with Conjecture 7.2) and `TB/Dcat.lean`:
- signed permutations are maps ℤ → ℤ (`SPf n`), given by their window (`Fw n w`); the generators S (`Sset`), length as the least number of generators in a word (`len`);
- `regD n`: the regions of α = (0,1,…,1,2), singletons for |i| ≤ n−2 and the blocks {n−1, n}, {−n, −(n−1)};
- `SplitPatD n w`: Definition 5.15 literally, over positions in [−n, n] (three different regions, 0 < j, π(i) = π(k)⁺ with the successor skipping 0, π(i) < π(j));
- `JsetD n` = J_α = {s₀, …, s_{n−2}} and `HparD n P`: no right descent at a generator of S ∖ J_α (the paper's own equivalent definition of the quotient, W^J = {w : ℓ(ws) > ℓ(w) for all s ∈ J}, with J = S ∖ J_α);
- `PaperD n`: the windows w with `SPw n w`, `HparD n (Fw n w)` and no split pattern, that is H_α(231).

Theorems (in `TB/Dcat.lean`):
- `TB.card_PaperD` (2 ≤ n): `(PaperD n).card = (2n).choose n − (2(n−1)).choose (n−1)`;
- `TB.fang_muhle_novelli_type_D_catalan` (2 ≤ n): `n * (PaperD n).card = (3n − 2) * (2(n−1)).choose (n−1)`.

The route follows the proof above. `HparD_iff` turns the parabolic condition into π(n−1) < π(n) (through `right_ascent` of `Cox.lean`); `splitPatD_iff` is Step 1; `descent_succ` is Step 2; `card_descents` is Step 3, with the insertion `ins` and deletion `del` as compositions of a value relabelling with the transposition of positions n−1, n, and the pattern `transfer` lemma; `card_Bset` gives |B_n| = C(2n,n) by summing the Conjecture 7.2 theorem at t = 0 over k (Vandermonde, `Nat.sum_range_choose_sq`).

`TB/DcatCheck.lean` evaluates the count in the kernel (`decide +kernel`) for n = 2 and 3 (4 and 14), from the same split-pattern definition with the parabolic condition read on the window, and proves that this window form equals `PaperD n` (`PaperD_eq_window`).

## Scripts
- `scripts/check_count.py N`: enumerates H_α(231) from Lemma 5.2 and Definition 5.15 for n ≤ N, and compares the count with (3n−2)/n·C(2n−2,n−1). It also prints the cover enumerator. Verified for N = 6.
- `scripts/check_bijection.py`: checks Steps 1 to 3 for n ≤ 6.
