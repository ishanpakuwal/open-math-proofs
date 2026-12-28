# Congruent Sturmian factor simplices: proof of O'Bryant's conjecture

**AI-assisted proof (Claude)**

**Source.** K. O'Bryant, *Sturmian words and the permutation that orders fractional parts*, arXiv [math/0211200](https://arxiv.org/abs/math/0211200) (2002); J. Algebraic Combin. 19 (2004), 91–115. Section 4 ("Unanswered questions") says:

> We have shown that the volume of the simplex F\_n(α) is independent of α. When are two such simplices actually congruent?
> Conjecture: For α, β ∈ (0, 1) irrational, F\_n(α) ≅ F\_n(β) (as simplices) iff F\_n(α) = F\_n(β) or F\_n(α) = F\_n(1 − β).
> We have verified this conjecture for n ≤ 20 by direct computation.

That is the arXiv text. The journal version states the same conjecture and says it was verified for n ≤ 10.

Here F\_n(α) is the set of n + 1 factors of length n of a Sturmian word of slope α, viewed as n + 1 points of {0,1}ⁿ ⊂ ℝⁿ (the vertices of a simplex of volume 1/n!, his Theorem 1.1).

**Result.** The conjecture is true for every n ≥ 1, with a complete Lean proof (see below). The proof uses one invariant, the sum of the squared edge lengths of the simplex. It is a strictly increasing function of min(α, 1 − α) across the Farey intervals of order n.

## Setup

Let 0 < α < 1 be irrational and n ≥ 1. The factors of length n of a Sturmian word of slope α are those of the mechanical words, w(x) = (⌊(i+1)α + x⌋ − ⌊iα + x⌋)\_{0≤i<n} for x ∈ [0,1) (Lothaire, *Algebraic Combinatorics on Words*, Ch. 2). Work on the circle ℝ/ℤ. Letter i of w(x) is 1 exactly when x + iα ∈ [1 − α, 1), that is, when

  x ∈ J\_i := [p\_{i+1}, p\_i), where p\_j := −jα mod 1 (j = 0, …, n).

The n + 1 points p\_0, …, p\_n are distinct and cut the circle into n + 1 half-open arcs. The word w(x) depends only on the arc containing x, and different arcs give different words. So F\_n(α) = {w(arc)}, with n + 1 elements. Each J\_i is a union of arcs, because its endpoints are cut points.

When α moves inside an open Farey interval of order n, no two points p\_j, p\_{j'} collide, because a collision needs (j − j')α ∈ ℤ with |j − j'| ≤ n. So the cyclic order of p\_0, …, p\_n is fixed, and so is F\_n(α), since whether an arc lies in J\_i depends only on that order. Also w(x) for slope 1 − α is the complement of a word for slope α, so F\_n(1 − α) = 𝟏 − F\_n(α), the set of complemented words. O'Bryant's condition "F\_n(α) = F\_n(1 − β)" is therefore "F\_n(β) is the complement of F\_n(α)".

## Three lemmas

**Lemma 1 (edge lengths).** For any N words u ∈ {0,1}ⁿ, Σ\_{pairs} |u − v|² = Σ\_{k<n} c\_k (N − c\_k), where c\_k is the number of words with a 1 in position k. Proof: |u − v|² is the Hamming distance, and a pair differs in position k exactly when one word has 1 there and the other has 0.

**Lemma 2 (column counts).** For F\_n(α), c\_k = ⌊(k+1)α⌋ − ⌊(k−n)α⌋ = ⌊(k+1)α⌋ + ⌊(n−k)α⌋ + 1.

Proof. c\_k is the number of arcs inside J\_k, which is the number of cut points p\_j in [p\_{k+1}, p\_k) (each arc counted by its left endpoint). Now p\_j lies there iff {(k+1−j)α} < α, and for 0 < α < 1, {mα} < α iff ⌊mα⌋ − ⌊(m−1)α⌋ = 1 (and otherwise the difference is 0). Sum over m = k+1−j for j = 0, …, n; the sum telescopes to ⌊(k+1)α⌋ − ⌊(k−n)α⌋. For irrational α, −⌊−x⌋ = ⌊x⌋ + 1, which gives the second form. ∎

Σ\_k c\_k is the sum of the heights (Hamming weights) of the factors, which O'Bryant studies in *On the sum of the heights of Sturmian factors* (arXiv math/0611365, 2006; he proves Σ\_k c\_k ≡ n mod 2). That paper also asks about the Gram matrix of F\_n(α). The invariant used here, Σ |u − v|², is determined by that Gram matrix, and Lemmas 1 and 2 give it in closed form.

So the sum of squared edge lengths of the simplex F\_n(α) is

  G\_n(α) = Σ\_{k=0}^{n−1} g(c\_k), g(c) = c (n + 1 − c), c\_k = ⌊aα⌋ + ⌊bα⌋ + 1 with a = k+1, b = n−k, a + b = n + 1.

**Lemma 3 (monotonicity).** (i) G\_n(1 − α) = G\_n(α). (ii) If α < 1/2, every c\_k ≤ h := ⌊(n+1)/2⌋ (equivalently 2c\_k ≤ n + 1). (iii) G\_n is strictly increasing across the Farey intervals of order n inside (0, 1/2).

Proof. (i) For irrational α and integer a ≥ 1, ⌊a(1−α)⌋ = a − 1 − ⌊aα⌋, so c\_k(1−α) = n + 1 − c\_k(α), and g(c) = g(n+1−c).

(ii) Since ⌊aα⌋ + ⌊bα⌋ ≤ ⌊(n+1)α⌋, we have c\_k ≤ ⌊(n+1)α⌋ + 1. If n is odd, (n+1)α < (n+1)/2 is a bound by an integer, so ⌊(n+1)α⌋ ≤ (n−1)/2 and c\_k ≤ (n+1)/2 = h. If n is even and α < n/(2n+2), then (n+1)α < n/2 and c\_k ≤ n/2 = h. If n is even and n/(2n+2) ≤ α < 1/2, then for 1 ≤ a ≤ n we have (a−1)/2 ≤ an/(2n+2) ≤ aα < a/2, so ⌊aα⌋ = ⌊(a−1)/2⌋. As a + b = n + 1 is odd, this gives c\_k = n/2 = h exactly.

(iii) Let r = p/m (in lowest terms, 2 ≤ m ≤ n) be a Farey fraction of order n in (0, 1/2), with Farey intervals I⁻ just below it and I⁺ just above. Each ⌊aα⌋ is nondecreasing in α, so every c\_k is at least as large on I⁺ as on I⁻. For k = m − 1 (a = m), ⌊mα⌋ goes from p − 1 to p, so c\_{m−1} strictly increases. By (ii), all values lie in {0, …, h}, and on these integers g is strictly increasing, because g(c+1) − g(c) = n − 2c ≥ n − 2(h − 1) > 0. Hence G\_n(I⁺) > G\_n(I⁻). ∎

## Theorem

**Theorem.** Let α, β ∈ (0,1) be irrational and n ≥ 1. The simplices F\_n(α) and F\_n(β) are congruent iff F\_n(β) = F\_n(α) or F\_n(β) = 𝟏 − F\_n(α) (= F\_n(1 − α)).

Proof. (⇐) The map x ↦ 𝟏 − x is an isometry of ℝⁿ.

(⇒) A congruence is an isometry of ℝⁿ carrying one vertex set onto the other, so it preserves the sum of the squared edge lengths: G\_n(α) = G\_n(β). Put α' = min(α, 1−α) and β' = min(β, 1−β), both in (0, 1/2). By Lemma 3(i), G\_n(α') = G\_n(β'). By Lemma 3(iii), α' and β' lie in the same Farey interval of order n, so F\_n(α') = F\_n(β'). Each of F\_n(α), F\_n(β) is F\_n(α') or its complement (Setup), so F\_n(β) ∈ {F\_n(α), 𝟏 − F\_n(α)}. ∎

Corollary: among the Σ\_{i≤n} φ(i) different factor sets of length n, two simplices are congruent only in the pairs {F, 𝟏 − F}. The single number "sum of squared edge lengths" separates all other pairs.

## Lean

[lean/OBryant.lean](lean/OBryant.lean) (574 lines, Lean 4.36.0, Mathlib v4.36.0; `lake build` in `lean/`, about 45 s on a built Mathlib) proves the theorem with only the axioms propext, Classical.choice and Quot.sound:

```lean
theorem OB.obryant_conjecture (n : ℕ) {α β : ℝ} (hα : Irrational α) (ha0 : 0 < α) (ha1 : α < 1)
    (hβ : Irrational β) (hb0 : 0 < β) (hb1 : β < 1) :
    (∃ f : E n ≃ᵢ E n, f '' Fn α n = Fn β n) ↔ Fn α n = Fn β n ∨ Fn α n = Fn (1 - β) n

theorem OB.factorSet_intercept {α : ℝ} (hα : Irrational α) (ρ : ℝ) (n : ℕ) :
    factorSet α ρ n = Fn α n
```

Here `E n` is `EuclideanSpace ℝ (Fin n)`, `factorSet α ρ n` is the set of length-n factors (as points of ℝⁿ) of the one-sided mechanical word s(i) = ⌊(i+1)α + ρ⌋ − ⌊iα + ρ⌋, i ≥ 0, and `Fn α n` is the case ρ = 0. The second theorem shows the factor set does not depend on the intercept, so the result covers every mechanical word of slope α. Every Sturmian word of slope α has the same factors as these (Lothaire, Ch. 2). That standard fact is not formalized. The Lean proof follows the hand proof with one change: it never names Farey intervals. For α ≤ β < 1/2, every column count c\_k is nondecreasing in the slope and 2c\_k ≤ n + 1. So equal invariants force ⌊mα⌋ = ⌊mβ⌋ for all |m| ≤ n, and then the factor sets are equal. It also proves that the n + 1 cut-point words are distinct, and that each is read on the one-sided orbit (via Dirichlet's approximation theorem).

## Checks

[check.py](check.py) (exact rational arithmetic) runs `python3 check.py 30 150` in about 3.5 minutes:

- (a) For every Farey interval of order n ≤ 30, it builds the factor set from the arcs and checks: n + 1 distinct words; the column counts of Lemma 2; Σ Hamming distances = G\_n; F\_n(1 − α) = complement; distinct intervals give distinct factor sets.
- (b) For n ≤ 150, G\_n is strictly increasing over the Farey intervals in (0, 1/2), and every c\_k ≤ ⌊(n+1)/2⌋.

A separate direct comparison of the full distance matrices (rows sorted) also found every congruence class to be exactly {F, 𝟏 − F} for n ≤ 30, matching O'Bryant's check for n ≤ 20.

## Lean

`lean/OBryant.lean` (574 lines, Mathlib) proves the conjecture in both directions, with nothing assumed, and uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. F\_n(α) is the set of length-n factors of the lower mechanical word ⌊(i+1)α⌋ − ⌊iα⌋, as points of ℝⁿ (Euclidean space), and `OB.factorSet_intercept` shows that every intercept ρ gives the same set, as the paper uses. The headline theorem `OB.obryant_conjecture` says: for irrational α, β ∈ (0, 1) and every n, some isometry of ℝⁿ maps F\_n(α) onto F\_n(β) if and only if F\_n(α) = F\_n(β) or F\_n(α) = F\_n(1 − β). The paper defines F\_n(α) as the factor set of any Sturmian word of slope α; that the upper mechanical words give the same set is the standard fact the paper quotes from Lothaire (Prop. 2.1.18), and it is not re-proved in Lean.

## Earlier work

No earlier answer was found. The search covered:

- GitHub issues, code and READMEs (arXiv id, author, "Sturmian" with simplex/congruent/Hamming), collections of AI-written results, DataCite (Zenodo) and an OpenAlex title search;
- the 13 works citing the journal version (OpenAlex), by title. O'Bryant's later *On the sum of the heights of Sturmian factors* (arXiv math/0611365, 2006) was read: it proves Σ c\_k ≡ n (mod 2) and does not treat congruence. Six more citing works were read in full (arXiv 2404.13524, 1511.09399, math/0310384, 2007.01132, 2512.13027 and Zenodo 24383096), and Shutov's 2014 paper in Chebyshevskii Sbornik was read too; they are about the permutation π\_{α,n}, not the simplices.

The journal version was also read: it still states the conjecture (verified there for n ≤ 10). Not read: Vuillon, *Balanced words* (Bull. Belg. Math. Soc. 2003); the University of Illinois 2012 thesis on Beatty ratios and Sturmian sequences; *Slow Beatty sequences, devious convergence, and partitional divergence* (Amer. Math. Monthly, 2016); and the 2026 Mat. Zametki paper *Finite sequences and the permutations they generate*.
