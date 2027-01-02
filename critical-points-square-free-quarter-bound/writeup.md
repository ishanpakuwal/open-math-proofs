# A square-free word never has exactly |w|/4 critical points (and Harju's Problem 1 as printed)

**AI-assisted proof (Claude)**

## The question

T. Harju, *Critical factorisation in square-free words*, RAIRO Theoretical Informatics and Applications 56 (2022), article 3 (doi 10.1051/ita/2022003; arXiv 2107.09421). Harju proves that every square-free ternary word w has η(w) ≥ |w|/4 critical points (his Theorem 10), and that for infinitely many lengths there are words with η(w) = |w|/4 + 1 (his Theorem 11, the words 0x02x10x02x0). He then asks:

> Problem 2. Does there exist a word w such that η(w) = |w|/4?

From the context, the words meant are square-free ternary words. The answer below holds for square-free words over any alphabet.

Only the arXiv version was read. We could not access the journal version, so the statements below refer to the arXiv text.

## Result

**Theorem.** Let w be a square-free word of length n ≥ 2 over any alphabet. Then 4 η(w) ≥ n + 1, that is, η(w) ≥ ⌊n/4⌋ + 1. For even n the proof gives 4 η(w) ≥ n + 2.

So the answer to Problem 2 is **no**. The bound is attained for infinitely many n by Harju's words 0x02x10x02x0, which have η = n/4 + 1 (n = 44 is one). It is not claimed for every n divisible by 4. An exhaustive search over all square-free ternary words up to length 52 agrees: 4η − n is never 0 or 1, it equals 2 only at n = 2 and 6, and for 14 ≤ n ≤ 52 it is at least 4. Over four letters (all words up to length 13) the value 2 also occurs at n = 10.

The theorem also gives Harju's Theorem 10. In the arXiv text, the proof of Theorem 10 shows that two non-critical points p < n/2 < q satisfy q − p ≥ n/4; since the critical points are the η points strictly between the two nearest such points, this yields η = q − p − 1 ≥ n/4 − 1, one less than stated. The argument below closes that gap and adds one more.

## Definitions (Harju's, in index form)

A word is w = w[0] … w[n−1]. A position is an integer p with 1 ≤ p ≤ n − 1. An integer k ≥ 1 is a *local period* at p if w[i] = w[i + k] for every i with p − k ≤ i < p, i ≥ 0 and i + k ≤ n − 1. This is exactly the condition that a repetition word of length k exists at p in Harju's sense (a word u with u = x′x or x = x′u, and u = yy′ or y = uy′, where w = xy, |x| = p): the letters of u are forced by w on both sides, and they agree exactly when the condition holds. ∂(w, p) is the least local period at p, ∂(w) the least period of w, and p is critical if ∂(w, p) = ∂(w). Since ∂(w) is a local period everywhere, ∂(w, p) ≤ ∂(w); so p is non-critical iff ∂(w, p) < ∂(w).

## Proof

Let w be square-free of length n.

**Step 1 (overflow).** If k is a local period at p with k ≤ p and p + k ≤ n, then w[p−k, p+k) is a square. So k > p (left overflow) or p + k > n (right overflow).

**Step 2 (both overflows give a period).** If k is a local period at p with k > p and p + k > n, the condition covers every i with i + k < n, so k is a period of w and ∂(w) ≤ k. (Harju, Lemma 4.)

**Step 3 (shapes).** Let p be non-critical with 2p < n and L = ∂(w, p) < ∂(w). By Steps 1 and 2, L > p and p + L ≤ n. (If L ≤ p, Step 1 forces p + L > n, impossible as 2p < n.) Symmetrically, if q is non-critical with 2q > n and R = ∂(w, q), then q + R > n and R ≤ q. If n = 2x, the position x is critical, since any local period at x overflows on one side, hence on both.

For such p and L, (1): w[i] = w[i + L] for all 0 ≤ i < p. For such q and R, (2): w[i] = w[i + R] for all i with q − R ≤ i and i + R < n.

**Step 4 (no crossing).** With p, q, L, R as in Step 3, it is impossible that both q ≤ p + L and q − R ≤ p.

Suppose both hold.
- If L = R: for i < p use (1), for i ≥ p ≥ q − R use (2). So L is a period of w, contradicting L < ∂(w).
- If L < R, put d = R − L. For q − d ≤ j < q we have j − L < p (as j < q ≤ p + L) and j − L ≥ q − R, so by (1) and (2), w[j] = w[j − L] = w[j + d] whenever j + d < n. If q + d ≤ n, then w[q−d, q+d) is a square. Otherwise d is a local period at q smaller than R, contradicting minimality.
- If L > R, put d = L − R. For p − d ≤ i < p, (1) gives w[i] = w[i + L], and (2) applied at i + L − R ≥ q − R (because i + L ≥ p + R ≥ q) gives w[i + L − R] = w[i + L]. So w[i] = w[i + d]. If d ≤ p, then w[p−d, p+d) is a square; otherwise d is a local period at p smaller than L.

(Step 4 is the claim behind Harju's proof of Theorem 10; the argument here is written out in full.)

**Step 5 (gap).** For non-critical p, q with 0 < p, 2p < n < 2q: by Step 4, p + L < q or p + R < q.
- In the first case p < L ≤ q − p − 1, so 2p ≤ q − 2, and with n < 2q this gives 4(q − p − 1) ≥ 2q ≥ n + 1.
- In the second case n − q < R ≤ q − p − 1, so 2q ≥ n + p + 2, and with 2p ≤ n − 1 this gives 4(q − p − 1) ≥ 2n − 2p ≥ n + 1.

**Step 6 (conclusion).** Let p0 be the largest non-critical position with 2p0 < n (p0 = 0 if there is none) and q0 the smallest non-critical position with 2q0 > n (q0 = n if none). Every position strictly between them is critical (the middle one by Step 3), so η ≥ q0 − p0 − 1.
- If both exist, Step 5 gives 4η ≥ n + 1.
- If only q0 exists: n − q0 < R ≤ q0, so n ≤ 2q0 − 1, and q0 ≥ 2; then 4η ≥ 4q0 − 4 ≥ 2q0 ≥ n + 1.
- If only p0 exists: p0 < L and p0 + L ≤ n give n ≥ 2p0 + 1, so 4η ≥ 4(n − 1 − p0) ≥ n + 1 because p0 ≥ 1.
- If neither exists, η = n − 1 and 4(n − 1) ≥ n + 1 for n ≥ 2.

For even n, the same computation with 2p ≤ n − 2 and 2q ≥ n + 2 gives n + 2. ∎

No property of the ternary alphabet was used: the bound holds for square-free words over any alphabet.

## Lean

`lean/CriticalPoints.lean` (Lean 4, Mathlib, 446 lines, compiles in a few seconds) proves the theorem. Words are functions ℕ → α with a length n (namespace `Crit`), and the result is also stated for lists (namespace `CritRep`):

- `Crit.main`: `SquareFree w n → 2 ≤ n → n + 1 ≤ 4 * eta w n`
- `Crit.problem2`: `4 * eta w n ≠ n`, the answer to Problem 2
- `Crit.harju_thm10`: `n ≤ 4 * eta w n`
- `Crit.no_cross` (Step 4) and `Crit.gap` (Step 5)
- `CritRep.crit_LP_iff_rep`: for a list l and p ≤ |l|, k is a local period at p in the index form exactly when Harju's repetition word of length k exists at p (u = x′x or x = x′u, and u = yy′ or y = uy′, where l = xy and |x| = p)
- `CritRep.main_list`, `CritRep.problem2_list`: the same statements for a list l that has no factor xx with x nonempty

`lp` and `per` are the least local period and the least period (`Nat.find`); `eta` counts the critical positions among 1, …, n − 1. Only the standard axioms are used (propext, Classical.choice, Quot.sound); no `sorry`, no `native_decide`. The sharpness examples are not in Lean: they come from Harju's Theorem 11 and the computer search.

## Checks

- `code/c.c`: exhaustive search over all square-free ternary words up to length 52 (minimum of 4η − n for each length).
- `code/k.c`: the same over 4 letters up to length 13 and 6 letters up to length 10 (minimum 2 at n = 10 over 4 letters, so n + 2 is attained for even n over larger alphabets).
- `code/cross.c`: checks the no-crossing lemma on every square-free ternary word up to length 40.

## Earlier claims

Searched before the proof work: GitHub issues, code and README searches (arXiv id, title words, "critical factorisation/factorization" with "square-free", "Harju" with "critical"), the usual collections, Z. He's index, DataCite, isitsolved, and OpenAlex (the journal version has no citing works). Nothing found that answers Problem 2.

## Second result: Harju's Problem 1, as printed

In the same paper, Harju writes w\_x = 0x02x10x02x0 for a ternary word x. When w\_x is square-free it has exactly |x| + 3 critical points (his Theorem 11), and he builds such x for the lengths 4^k + 5. He asks (arXiv text, as printed):

> Problem 1. Does there exist, for all n, a word x of length n ≥ 20 such that wx ?

The printed sentence is incomplete. We read it as "such that w\_x is square-free". Read this way, the answer is **no**: no ternary word x of length 24 or 25 makes w\_x square-free.

More precisely, for |x| ≤ 25 such an x exists exactly when |x| ∈ {9, 16, 18, 20, 21, 22, 23}. Such words exist for every length from 26 to 60 (in Lean) and, by computer search, for every length from 26 to 198. Whether they exist for every length n ≥ 26 is open. Examples: |x| = 20 gives x = 12010212021012102012, and |x| = 26 gives x = 12010201210201021012102012.

**Proof.** A finite search. If w\_x is square-free, so is its factor 10x. The search builds x letter by letter and drops every prefix p for which 10p ends in a square. For each complete x that survives, it finds a square in w\_x.

**Lean.** `lean/HarjuProblem1.lean` (about 9 minutes, standard axioms, no `sorry`, no `native_decide`):
- `HarjuP1.problem1_no`: `¬ ∀ n, 20 ≤ n → ∃ x : List (Fin 3), x.length = n ∧ SqFree (W x)`
- `HarjuP1.lengths_upto_25`
- `HarjuP1.exists_26_60`

The search is a Boolean function checked by `decide +kernel`, split into subtrees for lengths 24 and 25. Soundness (`search_sound`) and completeness of the square test (`sqFree_of_hasSq`) connect it to the plain definition: `SqFree l` means that no `u ++ u` with `u ≠ []` is a factor of `l`.

**Checks.** `code/p1.c` is the C search. `code/p1check.py` is an independent Python count: all 7,032 square-free x of length 24 and all 9,198 of length 25 give a square in w\_x.
