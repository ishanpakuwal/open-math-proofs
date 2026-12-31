# Monotonic squares in every base: Knuth's 1985 seminar conjecture

**AI-assisted proof (Claude)**

## Source

*Stanford's CS204 Problem Seminar 1985*, D. E. Knuth's problem seminar, edited by Ramsey Haddad, report
STAN-CS-85-1055 (https://cs.stanford.edu/~knuth/papers/cs1055.pdf), Problem 1, "Monotonic squares". Problem 1
asks for all n such that the decimal digits of both n and n² are nondecreasing. Base 10 was solved in the
seminar; see also OEIS A234841. For other bases the report states:

> "A base, b, has classes of infinitely many solutions iff b - 1 is divisible by the square of a prime number."
> "The infinitely repeatable digits will be those 0 < d < b - 1 such that d2 is divisible by b - 1."

The report proves only the "if" direction: "There are informal arguments that suggest that no other d's can
work for b", and "A rigorous formal proof looks messy."

## Result

Call n ≥ 1 *b-monotonic* if its base-b digits never decrease when read from the most significant digit.

**Theorem.** Let b ≥ 2. There are infinitely many n such that n and n² are both b-monotonic if and only if
b − 1 is divisible by the square of a prime. If b − 1 is squarefree, every solution has fewer than
(b + 2)·2^{b−1} digits.

**Corollaries.**
- The digit b − 1 is never infinitely repeatable. More precisely, a solution n ≥ b never ends in two or more
  digits b − 1.
- In every solution, a run of a digit u with (b − 1) ∤ u² has bounded length relative to the part below it.
  The run ends at most at position 2h + b + 2, where h is where the run starts (positions counted from the
  right, starting at 0). A run of such a digit at the end of n has length at most b + 2.

The second corollary does not settle the conjecture's sentence about *which* digits repeat infinitely
often: in principle a bad digit could still have long runs above a long stretch of good digits. Exact search
([scripts/runs.py](scripts/runs.py)) finds runs of bad digits of length at most 3 in bases 9, 10, 17, 19 and 26 (up to 11 to
16 digits). That sentence stays open.

## Proof of "if" (the families)

Let 0 < d < b − 1 with (b − 1) | d², and let k = d²/(b − 1). For L ≥ 1 put n = d·R_L + 1, where
R_L = (b^L − 1)/(b − 1) = 11…1 (L ones). Then n has digits d…d(d+1), so it is monotonic. Also

n² = d²R_L² + 2dR_L + 1 = k·b^L·R_L + (2d − k)·R_L + 1,

because d²R_L² = k(b^L − 1)R_L. So n² has digits k…k (L times), then (2d − k)…(2d − k) (L − 1 times),
then 2d − k + 1. Each of these is a digit, with no carries, and they are nondecreasing:
- k ≤ 2d − k, because d ≤ b − 1.
- 2d − k + 1 ≤ b − 1 is equivalent to (b − 1 − d)² ≥ b − 1. This holds because b − 1 − d is a positive
  multiple of m = ∏ p^{⌈e_p/2⌉}, where b − 1 = ∏ p^{e_p}, and m² ≥ b − 1.

So there are infinitely many solutions. Checked for all b ≤ 40 and L ≤ 12 ([scripts/chk.py](scripts/chk.py)).

## Proof of "only if"

Write the digits of n from the right as d₀, d₁, …, so that d₀ ≥ d₁ ≥ ⋯. Write S(x) for the base-b digit sum.

**Lemma 1 (monotonic numbers have a small digit sum).** If m is b-monotonic with last digit s, then
T(m) = (b − 1)m + s has digit sum s ≤ b − 1.
*Proof.* (b − 1)m + d₀ = Σ_{i≥1} (d_{i−1} − d_i) b^i. The coefficients are digits, so no carries occur, and
they sum to d₀. ∎

**Lemma 2 (cut).** Suppose (b − 1)W = P·b^G + Q with Q < b^J and J ≤ G. Then
S(W) ≥ ρ·(G − J), where ρ = P mod (b − 1). (When J > G the bound is trivial, so below we may always assume J ≤ G.)
*Proof.* Put p = ⌊P/(b − 1)⌋ and q = (ρ + Q)/(b − 1), which is an integer because P·b^G ≡ P ≡ ρ. Then
W = p·b^G + ρ·R_G + q. Also ρR_J + q < b^J, because (b − 1)(ρR_J + q) = ρb^J + Q < (b − 1)b^J. So W
consists of p·b^{G−J} + ρR_{G−J} on top of a block of J digits. The upper part shows the digit ρ repeated
G − J times. ∎

Now let n and n² both be monotonic, and let s = n² mod b, so that W = (b − 1)n² + s has S(W) ≤ b − 1 by
Lemma 1. Take a run of a digit u ≥ 1 in n, occupying positions h, …, G − 1. Then n mod b^G = u·R_G + e,
where e < b^h, and e ≥ 1 if h ≥ 1. Write n = x·b^G + u·R_G + e.

- **Run above position 0 (h ≥ 1).** (b − 1)n = A·b^G + B, with A = (b − 1)x + u and
  0 ≤ B = (b − 1)e − u < b^{h+1}. Hence (b − 1)W = (A²b^G + 2AB)·b^G + (B² + (b − 1)s). Here
  Q = B² + (b − 1)s < b^{2h+3}, and P = A²b^G + 2AB ≡ u² − 2u² = −u² (mod b − 1), because b ≡ 1, A ≡ u
  and B ≡ −u. By Lemma 2, if (b − 1) ∤ u² then ρ ≥ 1 and G ≤ 2h + 3 + (b − 1).
- **Final run (h = 0).** (b − 1)n = A·b^G − u, so (b − 1)W = (A²b^G − 2uA)·b^G + (u² + (b − 1)s), with
  Q < b³ and P ≡ −u² again. Here P ≥ 0, because A ≥ u ≥ 1 and b^G·A ≥ b·u ≥ 2u, so A²b^G ≥ 2uA. So if (b − 1) ∤ u², then G ≤ b + 2.
- **The digit b − 1.** A run of b − 1 can only be the final run. If G ≥ 2, then n ≡ −1 (mod b²), so
  n² ≡ 1 (mod b²). Then n² has digit 0 in position 1, and monotonicity forces n² < b, which is impossible
  for n ≥ b. So G ≤ 1.

If b − 1 is squarefree and 1 ≤ u ≤ b − 1, then (b − 1) | u² forces (b − 1) | u, so u = b − 1. Therefore
every run satisfies one of these bounds:
- G ≤ 1, for a final run of b − 1;
- G ≤ b + 2, for any other final run;
- G ≤ 2h + b + 2, for a run that starts at position h ≥ 1. The run just below it has a larger digit.

By induction on b − 1 − u, a run of digit u ends at position at most (b + 2)(2^{b−u} − 1). Indeed
2(b + 2)(2^{j} − 1) + b + 2 = (b + 2)(2^{j+1} − 1). Since u ≥ 1, n has fewer than (b + 2)·2^{b−1} digits,
and there are finitely many solutions. ∎

## Checks

- Exact counts by length agree with the theorem for b ≤ 13 ([scripts/m.py](scripts/m.py)). For squarefree b − 1, solutions
  stop at length 3 or 4. For the other bases they continue at every length.
- Long solutions for b = 5, 9, 10, 13, 17, 19 ([scripts/f.py](scripts/f.py)) use only the predicted repeatable digits.
- The families were checked for b ≤ 40 ([scripts/chk.py](scripts/chk.py)).

## Earlier claims

We found no earlier proof of the base-b statement. OEIS A234841 and A028819 cover base 10 only, and the Diophante page cited there does base 10. The International Tournament of Young Mathematicians 2009, Problem 3 ("Monotonic Squares"), studies squares with monotone digits (only the square, not its root, is required to be monotone) and asks to "investigate the problem in other bases"; we found no published team solutions. Searched: GitHub issue, code and README searches; indexes of AI-written preprints and results; DataCite (Zenodo); OpenAlex (title and topic searches); a web search.

## The second sentence (which digits repeat): still open

Call a digit u *bad* if (b − 1) ∤ u², or u = b − 1. The 1985 report's second sentence says that only good digits can repeat without bound. It is still open. Here is a reformulation and the search evidence.

**Reformulation.** Let d_0 ≥ d_1 ≥ ⋯ be the digits of n, and let M(p) = Σ_{i+j=p} d_i d_j, so that n² = Σ M(p) b^p. Then (b − 1)n² = −Σ_p ΔM(p) b^p, where ΔM(p) = M(p) − M(p−1). Also ΔM(p) = d_p² − C(p), where C(p) is the sum of δ_kδ_l over the ordered pairs of run boundaries L_k, L_l ≤ p with L_k + L_l > p (δ_k is the drop in digit at L_k). ΔM is constant between the O(b²) breakpoints L_k and L_k + L_l. Applying the cut lemma on each breakpoint-free stretch shows that when n² is monotonic, ΔM(p) ≡ 0 (mod b − 1) at all but K(b) positions p. Exact checks agree: in bases 10, 17 and 26, at most 10 positions fail.

Whether bad digits can repeat without bound is **still open**.

**Evidence.** We searched exhaustively, growing n from its low digits and pruning on the low digits of n² ([scripts/tree.py](scripts/tree.py)). The longest bad run is 2 in base 10 up to 60 digits, 3 in base 17 up to 30 digits, 3 in base 26 and 2 in base 28 up to 20 digits, 4 in base 37 up to 16 digits, and 3 in base 50 up to 12 digits. The long bad runs are always 1s at the top. The limiting real-number model ([scripts/cont.py](scripts/cont.py)) has no configuration with a bad run, for b − 1 ∈ {4, 8, 9, 12, 16, 18} with up to 4 boundaries.

## What Lean checks

[lean/MonotonicSquares.lean](lean/MonotonicSquares.lean) (701 lines, Lean 4 with Mathlib; it uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`; there is no `sorry`, `native_decide` or `bv_decide`). Monotonic is stated with `Nat.digits` (least significant digit first): `(Nat.digits b n).Pairwise (· ≥ ·)`.

- `MonoSq.monotonic_squares (b) (hb : 2 ≤ b)`: the set {n | n and n² are b-monotonic} is `Set.Infinite` iff `∃ p, p.Prime ∧ p ^ 2 ∣ b - 1`.
- `MonoSq.digits_length_lt`: if b − 1 is `Squarefree` and n, n² are b-monotonic, then `(Nat.digits b n).length < (b + 3) * 2 ^ (b - 1)`. This is slightly weaker than the (b + 2)·2^{b−1} proved by hand above, because the Lean induction carries a cruder constant.
- The pieces: `cut` (Lemma 2), `W_digits` and `telescope` (Lemma 1), `run_bound` (the run inequality G ≤ 2h + b + 2 for (b − 1) ∤ u²), `no_double_top` (the digit b − 1), and `family` (the infinite families).

## Limits

- The conjecture's second sentence, that bad digits never repeat infinitely often, is open.
