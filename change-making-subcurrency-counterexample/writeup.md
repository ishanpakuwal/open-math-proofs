# A counterexample to Conjecture 7.6 of Adamaszek and Adamaszek (change-making sub-currencies)

**AI-assisted proof (Claude)**

## The conjecture

A *currency* is A = (1, a_1, ..., a_k) with 1 < a_1 < ... < a_k. It is *orderly* (also called canonical) if the greedy algorithm pays every amount with the fewest coins.

Anna Adamaszek and Michał Adamaszek, *Combinatorics of the change-making problem*, European J. Combin. 31 (2010) 47–63 (arXiv:0801.0120, as Niewiarowska–Adamaszek), classify which index sets P ⊂ {0, ..., k} are *hereditary*. A set is hereditary if, for every orderly currency, the sub-currency on those indices is orderly too. They prove that only five types can be hereditary. Types 1, 2, 3 and 5 are hereditary, and Section 7 conjectures that type 4 is as well:

> **Conjecture 7.6.** If A = (1, a_1, ..., a_k) is orderly, then the currency (1, a_1, a_2, a_l) is also orderly for every 4 ≤ l ≤ k.

They prove it when a_2 > 2a_1 and a_3 > 2a_2 (Theorem 7.7). The closing section lists proving Conjecture 7.6 as the step that would finish the classification of orderly sub-currencies.

## Result

**Theorem.** For every a ≥ 6, the currency

  C_a = (1, 2, a, a+1, 2a, 2a+1, 3a, 4a)

is orderly, but its sub-currency (1, a_1, a_2, a_5) = (1, 2, a, 2a+1) is not. So Conjecture 7.6 is false. The smallest member is C_6 = (1, 2, 6, 7, 12, 13, 18, 24), where the sub-currency (1, 2, 6, 13) pays 18 greedily as 13+2+2+1 (4 coins), while 6+6+6 uses 3.

Appending multiples of the top coin keeps C_a orderly (their Lemma 7.4). So the set {0, 1, 2, 5} ⊂ {0, ..., k} is not hereditary for any k ≥ 7, and type 4 is not hereditary in general.

## Proof

**The sub-currency is not orderly.** In (1, 2, a, 2a+1), greedy pays 3a as (2a+1) + (a−1), and a−1 is paid with coins 2 and 1. That uses 1 + ⌈(a−1)/2⌉ coins, which is at least 4 when a ≥ 6. But 3a = a + a + a uses 3 coins.

**C_a is orderly.** Write each coin as v = αa + β with β ∈ {0, 1, 2}:

| coin | 1 | 2 | a | a+1 | 2a | 2a+1 | 3a | 4a |
|---|---|---|---|---|---|---|---|---|
| (α, β) | (0,1) | (0,2) | (1,0) | (1,1) | (2,0) | (2,1) | (3,0) | (4,0) |
| α + 2β | 2 | 4 | 1 | 3 | 2 | 4 | 3 | 4 |

So every coin has weight α + 2β ≤ 4. (C_a is exactly the set of all positive αa + β with β ≤ 2, α ≥ 0 and α + 2β ≤ 4.)

*Lower bound.* Let x = qa + s with 0 ≤ s < a. Take any payment of x with N coins, and let Q and T be the sums of the α's and β's. Then x = Qa + T, so T ≡ s (mod a). Since T ≥ 0, we get T = s + ja for some j ≥ 0, and then Q = q − j. Summing the weights gives

  4N ≥ Q + 2T = q + 2s + j(2a − 1) ≥ q + 2s,

so N ≥ ⌈(q + 2s)/4⌉.

*Greedy meets the bound.* Write q = 4t + p with 0 ≤ p ≤ 3. Greedy takes t coins of 4a. The rest, y = pa + s < 4a, is handled as follows. The leftover after the big coin is always below a, so only the coins 2 and 1 pay it, using ⌈r/2⌉ coins for an amount r.
- p = 3: 3a, then s. Total 1 + ⌈s/2⌉.
- p = 2: 2a if s = 0; otherwise 2a+1, then s−1. Total 1 + ⌈(s−1)/2⌉ (or 1).
- p = 1: a if s = 0; otherwise a+1, then s−1. Total 1 + ⌈(s−1)/2⌉ (or 1).
- p = 0: ⌈s/2⌉.

Checking the parity of s in each case, the greedy count is t plus this number, which equals ⌈(q + 2s)/4⌉ in every case. For example, p = 1 and s = 2m+1 gives 1 + m = ⌈(4m+3)/4⌉. So greedy is optimal for every amount, and C_a is orderly. ∎

The proof works for every a ≥ 3. The bound a ≥ 6 is needed only for the sub-currency to fail.

## Computer checks

- `verify.py` (independent of the search) uses dynamic programming to check, for 3 ≤ a ≤ 60, that C_a is orderly for all amounts up to 20a. That is well past the Kozen–Zaks bound a_6 + a_7 = 7a, beyond which no first counterexample can occur. It also checks that (1, 2, a, 2a+1) fails exactly when a ≥ 6, with first failure at 3a, and that greedy uses ⌈(q+2s)/4⌉ coins.
- `search.c` searches all currencies, pruned by their Theorem 3.4 (all differences in A(a_1)). It found no counterexample with k ≤ 5 and coins ≤ 100, nor with k = 6 and coins ≤ 60. With k = 7 and coins ≤ 75, every counterexample found has l = 5. The first is C_6; other forms also appear, such as (1, 2, a, a+1, 2a, 3a+1, 4a, 6a). So C_6 has the fewest coins among currencies with coins up to 60 to 75 (computed, not proved in general).
- Not settled: whether l = 4 can fail ({0, 1, 2, 4} hereditary?). No failure with l = 4 appeared in these searches.

## Earlier claims

Searched GitHub code, issues and repositories, Zenodo, the 10m-u open-problems catalog, the kolin results list and the web, on 2026-12-27. Two later papers cite the conjecture's source but do not mention Conjecture 7.6: Cai (arXiv:0809.0400) and Suzuki–Miyashiro (arXiv:2111.12392). Van Cott–Zhang (arXiv:2303.00078, 2025) cite another conjecture from the same paper, on +/− patterns, and do not mention 7.6 either. No counterexample or proof was found. The published EJC text was not read; the arXiv v2 (Aug 2008) already includes the referee's changes.

## Lean check

File: `ChangeMaking.lean` (Lean 4.36.0, Mathlib v4.36.0). It compiles with no `sorry`, and `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`. It uses no `native_decide`.

**Checked in Lean, nothing assumed:**
- Definitions, taken literally. `gc A x` is the number of coins the greedy algorithm uses: it repeatedly takes the largest coin of `A` that is at most the remaining amount. `Orderly A` says that for every amount `x`, every list of coins from `A` summing to `x` has at least `gc A x` coins.
- `lower`: the weight bound. For `x = qa + s` with `0 ≤ s < a`, any payment with `N` coins of `C_a` satisfies `4N ≥ q + 2s`.
- `gc_Ca`: greedy on `C_a` uses exactly `⌈(q + 2s)/4⌉` coins. This is the case check on `q mod 4`.
- `Ca_orderly`: `C_a = (1, 2, a, a+1, 2a, 2a+1, 3a, 4a)` is orderly for every `a ≥ 3` (the write-up needs only `a ≥ 6`).
- `sub_not_orderly`: for every `a ≥ 6`, `(1, 2, a, 2a+1)` is not orderly. Greedy pays `3a` with `1 + ⌈(a−1)/2⌉ ≥ 4` coins, while `a + a + a` uses 3.
- `family`: for every `a ≥ 6`, the sorted list `(1, 2, a, a+1, 2a, 2a+1, 3a, 4a)` is orderly, and its sub-currency `(1, a_1, a_2, a_5)` is not.
- `conj76_false`: the negation of Conjecture 7.6. In Lean, `Conj76` says that for every strictly increasing list `A` that starts with 1 and is orderly, `{1, a_1, a_2, a_l}` is orderly for every `4 ≤ l ≤ k`.

**Assumed:** nothing.

**By hand only:** the computer search (`search.c`, `verify.py`) and the remark on which currencies it covered. These are not part of the theorem.
