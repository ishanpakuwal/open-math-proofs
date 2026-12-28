# Coefficients of the Eisenstein polynomials in the Carlitz tower for f(Y) = Y: Künzer–Wirsing Conjecture 6.11 settled

**AI-assisted proof (Claude)**

## Status

M. Künzer and E. Wirsing, *On coefficient valuations of Eisenstein polynomials*, arXiv:math/0307219 (2003); J. Théor. Nombres Bordeaux 17 (2005) 801–823, Conjecture 6.11. The conjecture is unchanged in the journal version and in the version on Künzer's web page (dated 2006, with an addendum from 2010).

- **Theorem 1.** The conjecture is **true when q = p is prime**.
- **Theorem 1′.** The conjecture is **false whenever q = p^ρ with ρ ≥ 2** (p odd, as in the paper), for every m ≥ 1 and every i ≥ 2. The smallest case is q = 9, i = 2, j = 43. There the coefficient a\_{2,43} is 0, but the conjecture predicts valuation 6·9^{m−1}.
- **Theorem 2** (the corrected statement, proved for every prime power q). a\_{i,j} = 0 exactly when binom(d\_{k+1}, d\_k) ≡ 0 (mod p) for some k. Otherwise v\_{ϖ\_m}(a\_{i,j}) = q^{m−1}·Σ\_k d\_k, as conjectured. There is also an explicit closed formula for every a\_{i,j} (formula (3) below).
- **Lean.** All three theorems are proved in Lean for the paper's own objects: the Carlitz tower, E\_m as the paper's fixed field, the minimal polynomials over E\_m and the valuation v\_{ϖ\_m}. Nothing is left by hand; see the Lean section.

The printed condition "(i) or (ii)" always forces binom(d\_{k+1}, d\_k) ≡ 0 (mod p). So the printed vanishing criterion is sufficient but, once ρ ≥ 2, not necessary. That gap is the only way the conjecture fails.

## The conjecture

Notation is the paper's. p ≥ 3 is prime, q = p^ρ, Z = F\_q[Y], and f(Y) = Y. The Carlitz module is φ\_Y(x) = x^q + Yx. θ\_n is a generator of the Y^n-torsion with φ\_Y(θ\_{n+1}) = θ\_n, and θ\_1^{q−1} = −Y. ϖ\_n = N\_{F\_n|E\_n}(θ\_n) = −θ\_n^{q−1}, so ϖ\_1 = Y, and E\_n = F\_q(Y)(ϖ\_n) has degree q^{n−1} over F\_q(Y). Fix m ≥ 1 and write

  μ\_{ϖ\_{m+i}, E\_m}(X) = X^{q^i} + Σ\_{j∈[1,q^i−1]} a\_{i,j} X^j − ϖ\_m.

**Conjecture 6.11.** For j ∈ [1, q^i], write q^i − j = Σ\_{k∈[0,i−1]} d\_k q^k with digits d\_k ∈ [0, q−1]. Consider the conditions

 (i) d\_{k+1} < d\_k for some k ∈ [0, i−2];
 (ii) v\_p(d\_{k+1}) > v\_p(d\_k) for some k ∈ [0, i−2].

If (i) or (ii) holds, then a\_{i,j} = 0. If neither holds, then v\_{ϖ\_m}(a\_{i,j}) = q^{m−1}·Σ\_k d\_k.

## Proof

**Step 0: reduction to one polynomial.** The paper's Lemma 6.8 gives μ\_{ϖ\_{m+1},E\_m}(X) = g(X) − ϖ\_m, where

  g(X) = Σ\_{j∈[1,q]} Y^{q−j} X^j = X(X^q − Y^q)/(X − Y) = X(X − Y)^{q−1}.

So g(ϖ\_{n+1}) = ϖ\_n for every n. Hence ϖ\_{m+i} is a root of h\_i(X) − ϖ\_m, where h\_i = g∘g∘…∘g (i times). This polynomial is monic of degree q^i = [E\_{m+i} : E\_m], so it is the minimal polynomial. So a\_{i,j} = [X^j] h\_i, a polynomial in Y with coefficients in F\_p.

E\_m is purely ramified of index q^{m−1} over the place Y, and ϖ\_1 = Y. So for 0 ≠ a ∈ F\_q[Y], v\_{ϖ\_m}(a) = q^{m−1}·v\_Y(a), where v\_Y(a) is the lowest power of Y that occurs in a. It therefore suffices to find [X^j] h\_i exactly.

**Step 1: a closed form for h\_i.** Let Φ\_i = φ\_Y∘…∘φ\_Y = φ\_{Y^i} (i times). It is an additive polynomial, Φ\_i(x) = Σ\_{k=0}^{i} c\_{i,k} x^{q^k}, with c\_{0,0} = 1 and

  c\_{i+1,k} = c\_{i,k−1} + Y^{q^k} c\_{i,k}   (c\_{i,−1} = c\_{i,i+1} = 0),   (1)

because Φ\_{i+1}(x) = Φ\_i(x^q + Yx) and Φ\_i is additive. Put e\_k = (q^k − 1)/(q − 1) and S\_i(X) = Σ\_k c\_{i,k} (−X)^{e\_k}. Then Φ\_i(θ) = θ·S\_i(−θ^{q−1}) for an indeterminate θ.

*Claim:* h\_i(X) = X·S\_i(X)^{q−1}.

Since q − 1 is even, g(−θ^{q−1}) = −θ^{q−1}(θ^{q−1} + Y)^{q−1} = −φ\_Y(θ)^{q−1}. By induction on i, h\_i(−θ^{q−1}) = −Φ\_i(θ)^{q−1}: indeed h\_{i+1}(−θ^{q−1}) = h\_i(g(−θ^{q−1})) = h\_i(−φ\_Y(θ)^{q−1}) = −Φ\_i(φ\_Y(θ))^{q−1}, and Φ\_i∘φ\_Y = Φ\_{i+1}. Now −Φ\_i(θ)^{q−1} = (X·S\_i(X)^{q−1}) evaluated at X = −θ^{q−1}. Substituting the non-constant polynomial −θ^{q−1} for X is injective, so the claim follows.

**Step 2: each coefficient is a single term.** By the multinomial theorem,

  h\_i(X) = Σ\_{n} binom(q−1; n\_0,…,n\_i) · Π\_k ((−1)^{e\_k} c\_{i,k})^{n\_k} · X^{1+Σ\_k n\_k e\_k},

summed over all n = (n\_0,…,n\_i) with n\_k ≥ 0 and Σ n\_k = q − 1. Since q^i − 1 = (q−1)e\_i, the exponent 1 + Σ n\_k e\_k equals q^i − N with

  N = Σ\_k n\_k (e\_i − e\_k) = Σ\_k n\_k (q^k + q^{k+1} + … + q^{i−1}) = Σ\_{r=0}^{i−1} d\_r q^r,  where d\_r = n\_0 + … + n\_r.   (2)

Each d\_r ≤ q − 1, so the d\_r are exactly the base-q digits of N. They are non-decreasing, and n is recovered from them by n\_0 = d\_0, n\_r = d\_r − d\_{r−1} and n\_i = q − 1 − d\_{i−1}. So the n's correspond one to one to the non-decreasing digit strings, and each X^j gets at most one term:

  a\_{i,j} = binom(q−1; n) · Π\_k ((−1)^{e\_k} c\_{i,k})^{n\_k} if the digits of q^i − j are non-decreasing, and a\_{i,j} = 0 otherwise.   (3)

**Step 3: when the multinomial vanishes mod p.** Peeling off one part at a time, binom(q−1; n) = Π\_{r=1}^{i−1} binom(d\_r, d\_{r−1}) · binom(q−1, d\_{i−1}). Every base-p digit of q − 1 is p − 1, so by Lucas's theorem binom(q−1, d) ≢ 0 (mod p) for all 0 ≤ d ≤ q − 1. Hence binom(q−1; n) ≢ 0 (mod p) exactly when binom(d\_r, d\_{r−1}) ≢ 0 (mod p) for all r. By Lucas, that means every base-p digit of d\_{r−1} is at most the corresponding digit of d\_r. This already implies d\_{r−1} ≤ d\_r, so the case "digits not non-decreasing" in (3) is covered by the same criterion.

**Step 4: valuations.** By (1) and induction, c\_{i,k} = Y^{i−k} + (terms of higher degree in Y). For k = 0, c\_{i+1,0} = Y·c\_{i,0}. For k ≥ 1, the term Y^{q^k}c\_{i,k} has order at least q^k + i − k > i + 1 − k. So c\_{i,k} ≠ 0 and v\_Y(c\_{i,k}) = i − k. When a\_{i,j} ≠ 0, (3) gives

  v\_Y(a\_{i,j}) = Σ\_k n\_k (i − k) = Σ\_{r=0}^{i−1} (n\_0 + … + n\_r) = Σ\_r d\_r.

This proves Theorem 2.

**Theorem 1 (q = p).** Here the digits are single base-p digits. So binom(d\_{k+1}, d\_k) ≡ 0 iff d\_{k+1} < d\_k, which is condition (i), and condition (ii) never holds without (i). Theorem 2 then reads exactly as Conjecture 6.11.

**Theorem 1′ (q = p^ρ, ρ ≥ 2).** Take d\_0 = p − 1 and d\_1 = p + 1 (both < q), and d\_r = q − 1 for 2 ≤ r ≤ i − 1. Then d\_0 < d\_1 ≤ d\_2 ≤ …, and all the v\_p(d\_r) are 0. So neither (i) nor (ii) holds, and the conjecture predicts v\_{ϖ\_m}(a\_{i,j}) = q^{m−1}(2p + (i−2)(q−1)). But binom(p+1, p−1) = p(p+1)/2 ≡ 0 (mod p), so a\_{i,j} = 0 by Theorem 2. For q = 9 and i = 2 this is j = 81 − (2 + 4·9) = 43. The computer check below finds the same coefficient equal to 0 by direct composition of polynomials, without using the proof.

## Checks

`check.py p q i` composes g with itself i times over F\_p and compares every coefficient with both the printed conjecture and Theorem 2.

| p, q, i | printed conjecture fails at | Theorem 2 fails at |
|---|---|---|
| 3, 3, 3 | 0 | 0 |
| 5, 5, 3 | 0 | 0 |
| 7, 7, 2 | 0 | 0 |
| 3, 9, 2 | 3 (j = 13, 16, 43) | 0 |
| 3, 9, 3 | 20 | 0 |
| 3, 27, 2 | 84 | 0 |
| 5, 25, 2 | 60 | 0 |

In every failure the conjecture predicts a nonzero coefficient and the coefficient is 0.

The hand proof uses the paper's Lemma 6.8 (with its proof in the paper) and the degree [E\_{m+i} : E\_m] = q^i from the paper's Proposition 6.3 and Section 6.2. The Lean proof derives both from Eisenstein's criterion instead, and proves the ramification statement and E\_m = F\_q(Y)(ϖ\_m) as well. Everything after Step 0 is a statement about one explicit polynomial over F\_p[Y].

## Lean

The folder `lean/` is a Lake project (Lean 4.36.0, Mathlib v4.36.0, 1,661 lines, no `sorry`). A clean build in a fresh directory passes in under two minutes. Every theorem below depends only on the axioms `propext`, `Classical.choice` and `Quot.sound` (`KunzerWirsing/Axioms.lean` prints them). F\_q is replaced by any field K of characteristic p (finite with q elements where the fixed field is concerned), p odd, q = p^ρ. Nothing is left by hand.

**The paper's objects.**

- `KW.IsCarlitz θ`: θ\_1 ≠ 0, θ\_1^q + Yθ\_1 = 0 and θ\_{n+1}^q + Yθ\_{n+1} = θ\_n (Section 6.4). `KW.carlitz_isTower`: ϖ\_n = −θ\_n^{q−1} satisfies ϖ\_1 = Y and g(ϖ\_{n+1}) = ϖ\_n (`KW.IsTower`). `KW.exists_tower`: such towers exist.
- `KW.finrank_θ`: [F\_q(Y)(θ\_m) : F\_q(Y)] = (q−1)q^{m−1}. The reason is that −(h\_{m−1}(−X^{q−1}) − Y) is Eisenstein at Y.
- `KW.exists_σ_of_ne_zero`: for every c ∈ F\_q^\* there is an automorphism of F\_m = F\_q(Y)(θ\_m) with θ\_m ↦ cθ\_m. This is the paper's group C\_{q−1}. `KW.fixedField_eq`: an element of F\_m is fixed by all of them iff it lies in F\_q(Y)(ϖ\_m). So the paper's E\_m (the fixed field of C\_{q−1}) equals F\_q(Y)(ϖ\_m). The proof is Artin's theorem plus the degree count.
- `KW.minpoly_rel`: for m ≥ 1, the minimal polynomial of ϖ\_{m+i} over E\_m is h\_i(X) − ϖ\_m (Lemma 6.8 iterated), with Eisenstein at Y and the tower law. `KW.coeff_minpoly_L`: in L, a\_{i,j} = [X^j] h\_i for j ≥ 1.

**Valuations.** `KW.IsYadic v`: v is a valuation of L, trivial on K, with v(Y) < 1 (in Mathlib's multiplicative convention). `KW.IsYadic.val_ϖ`: v(Y) = v(ϖ\_n)^{q^{n−1}} for every n ≥ 1 (total ramification). `KW.IsYadic.val_poly`: v(a) = v(Y)^{v\_Y(a)} for 0 ≠ a ∈ K[Y]. Together, v(a) = v(ϖ\_m)^{q^{m−1}·v\_Y(a)}, which is v\_{ϖ\_m}(a) = q^{m−1}·v\_Y(a) once v is normalised by v\_{ϖ\_m}(ϖ\_m) = 1. `KW.exists_isYadic`: every extension L of K(Y) carries such a valuation (Chevalley's extension theorem applied to K[Y]\_(Y)), so none of the statements is vacuous.

**The conjecture as printed.** `KW.Conj611V v ϖ m` states Conjecture 6.11 for the coefficients of μ\_{ϖ\_{m+i},E\_m}, with v\_{ϖ\_m}(a\_{i,j}) = q^{m−1}·Σ d\_k written as v(a\_{i,j}) = v(ϖ\_m)^{q^{m−1}·Σ d\_k}. For every tower, every m ≥ 1 and every such v:

- `KW.conj611V_prime` (Theorem 1): it holds for q = p.
- `KW.not_conj611V` (Theorem 1′): it fails for every q = p^ρ with ρ ≥ 2.
- `KW.corrected_conjectureV` (Theorem 2): a\_{i,j} = 0 iff some binom(d\_{s+1}, d\_s) vanishes in K, and otherwise v(a\_{i,j}) = v(ϖ\_m)^{q^{m−1}·Σ d\_s}.
- `KW.conj611V_iff`: the statement is equivalent to `KW.Conj611`, the same conjecture for the coefficients of h\_i with Y-adic orders.

**The polynomial core.** `KW.h_closed` (h\_i = X·S\_i^{q−1}), `KW.corrected_conjecture`, `KW.conj611_prime`, `KW.not_conj611`, and `KW.μ0_irreducible` (h\_i(X) − Y is Eisenstein at Y).

## Earlier work and searches

- The conjecture is stated unchanged in the 2005 journal version and in the author's web version (2006, addendum 2010). OpenAlex lists three citing works of the journal version: two biographical articles on E. Wirsing (2006, 2023) and "Some additive Galois cohomology rings" (2005). None of them treats the conjecture, judging by title and topic.
- The author's later arXiv papers are on other subjects, and the 2010 addendum on his web page concerns a different question.
- No earlier answer was found (search of 28 December 2026). Web search, GitHub, DataCite and Zenodo records (deleted ones included) and several collections of AI-written results found nothing.
- The number field case (the paper's Section 5) is not addressed here.
