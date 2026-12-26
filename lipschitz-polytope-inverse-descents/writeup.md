# Inverse descents give the h\*-polynomial of every Lipschitz polytope (Sanyal–Stump, Conjecture 3.12)

**AI-assisted proof (Claude)**

## The question

R. Sanyal and C. Stump, *Lipschitz polytopes of posets and permutation statistics*, arXiv:1703.10586 (2017); J. Combin. Theory Ser. A (2018), doi:10.1016/j.jcta.2018.04.006.

Let (P, ⪯) be a finite poset on n elements, naturally labelled by 1, …, n (a ≺ b implies a < b), and let P̂ = P ∪ {0̂} with 0̂ labelled 0. The Lipschitz polytope is

L(P) = { x ∈ R^P : 0 ≤ x_b − x_a ≤ 1 for every cover a ⋖ b of P̂ }, with x_0̂ = 0.

For a permutation τ of [n] (with τ(0) = 0), τ is *descent-compatible*, τ ∈ DC(P), if for every a ∈ P the number of descents of τ along a saturated chain 0̂ = c_1 ⋖ c_2 ⋖ … ⋖ c_k = a does not depend on the chain. This number is des_{P,τ}(a). Their Theorem 3.7 says

h\*(L(P), z) = G^{Ldes}(P, z) := Σ_{τ ∈ DC(P)} z^{Ldes_P(τ)},

and they prove ides(τ) = Ldes_P(τ) when P is a rooted tree (Corollary 3.10). Here ides(τ) is the number of i ∈ {1, …, n−1} with τ⁻¹(i) > τ⁻¹(i+1). Based on FindStat data, they conjecture:

**Conjecture 3.12.** For every poset P, G^{Ldes}(P, z) = Σ_{τ ∈ DC(P)} z^{ides(τ)}.

## Result

**Theorem.** Conjecture 3.12 is true. More precisely, for every k ≥ 0 the integer points of kL(P) are in bijection with the functions r : P → {0, 1, …, k} whose "strict-descent count" along saturated chains from 0̂ is chain-independent. Counting the latter by their sorting permutation gives Σ_{τ∈DC(P)} z^{ides(τ)} / (1−z)^{n+1} as the Ehrhart series of L(P).

The proof does not use Theorem 3.7 except to identify its left side with h\*.

## Proof

Fix k ≥ 0. The integer points of kL(P) are the integer vectors y with y_0̂ = 0 and 0 ≤ y_b − y_a ≤ k for every cover a ⋖ b of P̂.

**Step 1 (division by k+1).** Call r : P → {0, …, k} *good* if there is q : P̂ → Z with q_0̂ = 0 and

  q_b = q_a + [r_b < r_a] for every cover a ⋖ b of P̂.   (∗)

For covers 0̂ ⋖ b, use the convention r_0̂ = −1, so the bracket is 0. Then q is unique, and q_a counts the strict descents of r along any saturated chain from 0̂ to a. So r is good exactly when that count is chain-independent.

The maps y ↦ (r, q), with q_a = ⌊y_a/(k+1)⌋ and r_a = y_a mod (k+1), and (r, q) ↦ y = (k+1)q + r are inverse bijections between the integer points of kL(P) and the good functions r:

* Let r be good and y = (k+1)q + r. For a cover a ⋖ b of P̂, y_b − y_a = (k+1)[r_b < r_a] + r_b − r_a. If r_b ≥ r_a, this is r_b − r_a ∈ [0, k]. If r_b < r_a, it is k+1 − (r_a − r_b) ∈ [1, k]. Covers 0̂ ⋖ b give y_b = r_b ∈ [0, k]. So y ∈ kL(P), and division of y by k+1 returns (q, r).
* Let y ∈ kL(P) and let q, r be its quotient and remainder. For a cover a ⋖ b, 0 ≤ y_b − y_a ≤ k < k+1, so q_b − q_a ∈ {0, 1}. It is 1 exactly when y_b crosses a multiple of k+1 that y_a does not, that is, when r_b < r_a. For 0̂ ⋖ b, y_b ≤ k gives q_b = 0. So (∗) holds, r is good, and (k+1)q + r = y.

Hence |kL(P) ∩ Z^n| = #{good r : P → {0, …, k}}.

**Step 2 (sorting).** Every function r : P → {0, …, k} has a unique sorting permutation τ = τ_r: list the elements of P by increasing value of r, breaking ties by increasing label. τ(a) is the position of a. Then

  r_{τ⁻¹(1)} ≤ r_{τ⁻¹(2)} ≤ … ≤ r_{τ⁻¹(n)},  with strict inequality at each i where τ⁻¹(i) > τ⁻¹(i+1), that is, at each i ∈ iDes(τ).

Conversely, every τ and every weakly increasing sequence of this kind in {0, …, k} that is strict on iDes(τ) comes from exactly one r. This is the standard decomposition behind the Eulerian/P-partition identities.

**Step 3 (good ⟺ τ_r ∈ DC(P)).** Let a ⋖ b be a cover of P, so a < b as labels. τ_r has a descent at this step (τ_r(a) > τ_r(b)) exactly when a is listed after b. Since ties are broken by increasing label and a < b, this happens exactly when r_a > r_b. Steps 0̂ ⋖ b are never descents (τ(0) = 0), and never strict drops by our convention. So along every saturated chain, the descents of τ_r are the strict drops of r. Hence des_{P,τ_r} is well defined (τ_r ∈ DC(P)) exactly when r is good, and then q = des_{P,τ_r}.

**Step 4 (counting).** For fixed τ ∈ DC(P) with ides(τ) = d, the number of sequences in Step 2 is the number of weakly increasing sequences 0 ≤ s_1 ≤ … ≤ s_n ≤ k − d, which is C(k − d + n, n). By Steps 1–3,

  |kL(P) ∩ Z^n| = Σ_{τ ∈ DC(P)} C(k − ides(τ) + n, n).

Multiply by z^k and sum over k ≥ 0. Using Σ_k C(k − d + n, n) z^k = z^d / (1 − z)^{n+1}, we get

  Σ_{k≥0} |kL(P) ∩ Z^n| z^k = Σ_{τ∈DC(P)} z^{ides(τ)} / (1 − z)^{n+1}.

L(P) is a full-dimensional lattice polytope in R^n, so the numerator is h\*(L(P), z). By Theorem 3.7 of Sanyal–Stump this equals G^{Ldes}(P, z). ∎

**Remarks.**
1. The proof shows directly that h\*(L(P), z) = Σ_{τ∈DC(P)} z^{ides(τ)}, independently of Theorem 3.7. Together with Theorem 3.7 this gives Conjecture 3.12. It also shows that the right side does not depend on the natural labelling chosen.
2. For an antichain the map is the identity (q = 0), and the identity is the classical Eulerian formula for the cube. For a chain it is the "base k+1 digits" picture of the Lipschitz condition.
3. The statistics are equidistributed but not equal permutation by permutation (the paper notes this already). The proof gives no explicit bijection of DC(P) carrying Ldes to ides.

## A consequence for Open problem 4.4 (symmetry part)

Sanyal–Stump's Theorem 4.3 says that when P̂ is ranked, the coefficients of h\*(L(P), z) are symmetric and unimodal. They prove it through the Gorenstein property and ask for a combinatorial proof (Open problem 4.4). They also note that the reversal τ ↦ τ̄, τ̄(a) = n+1−τ(a), maps DC(P) to itself but does not carry Ldes to n−1−Ldes. With ides it does, so the theorem above gives a combinatorial proof of the **symmetry** half:

* **τ̄ ∈ DC(P).** Take a saturated chain 0̂ = c_1 ⋖ c_2 ⋖ … ⋖ c_k = a. The step 0̂ ⋖ c_2 is never a descent. Each of the other k − 2 steps is a descent of τ̄ exactly when it is not a descent of τ. So des(τ̄|_C) = (k − 2) − des(τ|_C). Here k − 1 = ρ(a) is the same for all such chains because P̂ is ranked.
* **ides(τ̄) = n − 1 − ides(τ).** τ̄⁻¹(i) = τ⁻¹(n+1−i), so the word τ̄⁻¹(1) … τ̄⁻¹(n) is the reverse of τ⁻¹(1) … τ⁻¹(n). Reversing a word swaps its descents and ascents.

Hence h\*\_i = h\*\_{n−1−i} by an explicit involution on DC(P). This does not give unimodality. **Observed, not proved:** for every naturally labelled poset with at most 6 elements and P̂ ranked (3,262 labelled posets), Σ_{τ∈DC(P)} z^{ides(τ)} is γ-nonnegative, which would imply unimodality (`gamma_check.py`). The usual Foata–Strehl valley-hopping action on the words τ⁻¹ does not preserve DC(P), and "no double descents, counted by peaks" gives the γ-vector for most but not all of these posets (it fails for the diamond 1 < 2, 3 < 4). So we have no combinatorial proof of unimodality.

## Checks (`check.py`, output in `check_output.txt`)

* Both generating functions were computed from the definitions (DC(P), des_{P,τ}, Ldes as in (3.1)/(3.2) of the paper, ides). They agree for all 5,231 naturally labelled posets with at most 6 elements (labelled posets compatible with 1 < … < n) and for 60 random posets with 7 elements.
* The bijection y ↦ (q, r) was checked explicitly. It is one-to-one onto kL(P) ∩ Z^n for all naturally labelled posets with n ≤ 4 and k ≤ 3, and with n = 5 and k = 1.

* `gamma_check.py` (output in `gamma_check_output.txt`) checks, for all 3,262 naturally labelled posets with n ≤ 6 and P̂ ranked, that reversal preserves DC(P) and sends ides to n−1−ides, and that the h\*-polynomial is γ-nonnegative.

Run: `python3 check.py` (about 15 seconds) and `python3 gamma_check.py` (about 15 seconds).

## Earlier claims

No resolution was found. Searches covered: web searches; GitHub code search for "Lipschitz polytope", "descent-compatible" and the authors' names (no AI-swarm repository mentions it); Zenodo; the 10m-u open-problems catalog (not listed); and the citing paper of D'Alì–Delucchi (arXiv:2312.14088, which uses DC(P) for equivariant Ehrhart series but does not mention the conjecture). The conjecture appears in arXiv v1, the only arXiv version. The published JCTA text was only partly readable to us (as far as Example 3.6), so we could not confirm that the conjecture is still stated there as open.

## Lean check

`LipschitzPolytope.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound).

* **Checked:** Conjecture 3.12 in full, for every finite poset and every natural labelling (`conjecture`), and that the h\*-polynomial of L(P), defined as the numerator of the Ehrhart series, equals the generating function of ides over DC(P) (`hstar_ides`).
* **Assumed:** nothing. Theorem 3.7 of Sanyal–Stump is proved in the file too (`hstar_Ldes`), by the same argument as above with a different division: write y_a = k·q_a + r_a with r_a in 1, …, k (and q_a = r_a = 0 when y_a = 0), and sort by r, breaking ties first by larger q and then by smaller label. The places where the sorted sequence must be strict are then exactly the Lipschitz descents.
* **By hand:** the symmetry argument for ranked P̂ (Open problem 4.4).
* **By script:** the γ-nonnegativity observations.
