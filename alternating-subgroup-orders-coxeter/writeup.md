# Four questions on the alternating subgroup of a Coxeter group have negative answers

**AI-assisted proof (Claude)**

## The questions

Brenti, Reiner and Roichman, \*Alternating subgroups of Coxeter groups\*, J. Combin. Theory Ser. A 115 (2008) 845–877, [arXiv:math/0702177](https://arxiv.org/abs/math/0702177), study the even subgroup W⁺ of a Coxeter system (W, S). They pick a generator s₀ ∈ S and use Bourbaki's generators R = {r\_s = s₀s : s ≠ s₀}. They define:

- the length ℓ = ℓ\_{R∪R⁻¹} (word length in R ∪ R⁻¹);
- (odd) palindromes, which are elements with an odd palindromic word in R ∪ R⁻¹ (Definition 2.5.1);
- P\_L(w), the palindromes p with ℓ(pw) < ℓ(w);
- the left and right weak orders, which are the closures of w ⋖ rw (resp. w ⋖ wr) with r ∈ R ∪ R⁻¹ and length going up by one;
- the left strong order, which is the closure of w → pw with p a palindrome and length going up (Definition 2.6.1).

They prove that everything behaves well when s₀ is \*evenly-laced\* (every m(s₀, s) is even). For an arbitrary s₀ they ask:

- **Question 2.5.7.** Does P\_L(w) determine w ∈ W⁺?
- **Question 2.6.2.** Does P\_L(v) ⊆ P\_L(u) imply v ≤\_RW u?
- **Question 2.6.3.** Are all of these orders graded by ℓ, that is, do all maximal chains have the same length?
- **Question 2.6.4.** Do the weak orders form a meet semilattice in general?

## Results

The answer to all four is **no**. The smallest Coxeter groups in which s₀ is not evenly-laced already give counterexamples. One system and one choice of s₀ fail all four questions at once.

**Type B₃, s₀ the end node with m = 3** (W⁺ has 24 elements). Here t₀ changes a sign and t₁, t₂ swap neighbouring coordinates, with m(t₀,t₁) = 4, m(t₁,t₂) = 3 and s₀ = t₂. The generators are R = {a = s₀t₀, b = s₀t₁}.

- \*Question 2.5.7.\* The elements a b a b⁻¹ a and a b⁻¹ a b a are different but have the same P\_L.
- \*Question 2.6.2.\* P\_L(a b) ⊆ P\_L(a b⁻¹ a b a), but a b is not below a b⁻¹ a b a in the right weak order.
- \*Question 2.6.3.\* The left weak and right weak orders have maximal chains of lengths 4 and 6. The left strong order has maximal chains of lengths 5 and 6, and a cover b a b ⋖ a b a b⁻¹ a along which ℓ jumps from 3 to 5. So none of the orders is graded. The strong order is not even ranked by ℓ along its covers.
- \*Question 2.6.4.\* In the left weak order, b a b a and b a b⁻¹ a b a have no greatest lower bound.

**Type A₃, s₀ the middle node** (W⁺ ≅ A₄, 12 elements; R = {r₁ = s₂s₁, r₃ = s₂s₃}). This group already answers 2.6.2, 2.6.3 and 2.6.4.

- \*Question 2.6.4.\* The element r₃r₁⁻¹ = r₁r₃⁻¹ has length 2 and is maximal in the left weak order. The top r₁r₃r₁ = r₃r₁r₃ has length 3. Their common lower bounds are e, r₁ and r₃, and neither r₁ nor r₃ is below the other, so there is no meet. The same happens for r₁⁻¹r₃ = r₃⁻¹r₁.
- \*Question 2.6.2.\* P\_L(r₃r₁⁻¹) ⊆ P\_L(r₁r₃r₁), but r₃r₁⁻¹ is not below r₁r₃r₁ in the right weak order.
- \*Question 2.6.3.\* r₁⁻¹r₃ and r₃r₁⁻¹ are maximal in all three orders (left weak, right weak and left strong). So each order has maximal chains of lengths 2 (e < r₁ < r₃r₁⁻¹) and 3 (ending at the top).

**About the paper's Figure 2.2.** Checked against the figure on page 18 of arXiv math/0702177v1, whose caption says solid edges are the left weak order and solid plus dotted edges the left strong order. The A₃ diagram with distinct r₂ and r₂⁻¹ is the non-leaf case, and its labels (r₁⁻¹r₂ = r₂⁻¹r₁, r₂r₁⁻¹ = r₁r₂⁻¹, top r₂r₁r₂ = r₁r₂r₁) match our A₃ with the paper's r₂ = our r₃. The figure draws solid edges from the top down to all six elements of length 2, among them r₁⁻¹r₂ and r₂r₁⁻¹. Those two edges belong to neither the left weak nor the left strong order (Lean: `A3.fig22_edges`). Top·(r₁⁻¹r₂)⁻¹ and top·(r₂r₁⁻¹)⁻¹ are double transpositions of length 2, so they are neither generators in R ∪ R⁻¹ nor palindromes (the palindromes here are e, r₁^{±1}, r₃^{±1} and the top). Drawn with these two edges, the picture has a top above everything, which makes all three orders look graded and the weak order look like a meet semilattice.

**Computed, not in Lean.** Further cases:

- B₃ with s₀ the middle node (m = 4 and m = 3) fails 2.5.7, 2.6.2 and 2.6.3. Its strong order has a cover raising ℓ by 2. Its left weak order is a meet semilattice, though.
- A₄ with s₀ a leaf has a non-graded strong order (6 covers jump by 2).
- A₄ with s₀ the second node fails 2.6.2 and 2.6.4.
- For the evenly-laced choice in B₃ (s₀ the sign-change leaf), all four properties hold, as the paper proves. This serves as a check of the code.

The enumeration script is [scripts/check\_orders.py](scripts/check_orders.py).

Question 2.6.5 (is the strong order shellable?) was not examined.

## How it was checked

Exact enumeration in each finite group, realised as permutations: S₄ with adjacent transpositions for A₃, and signed permutations of {±1, ±2, ±3} for B₃. ℓ comes from a breadth-first search in the Cayley graph of R ∪ R⁻¹. The palindromes are the closure of R ∪ R⁻¹ under x ↦ a x a. This agrees with the paper's Proposition 2.5.3 (P(W⁺) = T̂ s₀), which the script asserts.

## Lean

[lean/AlternatingOrders.lean](lean/AlternatingOrders.lean): 1,928 lines, Lean 4.36.0 with Mathlib tag v4.36.0, standard axioms only, no `native_decide`. The generator scripts are [mk.py](scripts/mk.py), [mk2.py](scripts/mk2.py), [mkA2.py](scripts/mkA2.py), [mkB2.py](scripts/mkB2.py) and [coxeter\_presentation\_emit.py](scripts/coxeter_presentation_emit.py).

- **Generic definitions:**
  - word length (`IsWordLen`);
  - odd palindromic words (`IsPal`, Definition 2.5.1);
  - `P_L`;
  - the left and right weak orders and the left strong order, each as `ReflTransGen` of the paper's relation (Definition 2.6.1);
  - covers and maximal chains.
- **For each group:**
  - `ell_spec` proves that the tabulated `ell` is the word length on the listed elements, and that the list is exactly the set of products of words in R ∪ R⁻¹;
  - `pal_iff` proves that the listed palindromes are exactly the palindromes.
- **Headlines:**
  - `B3.all_four_B3`: all four questions fail for B₃ with s₀ the end node joined by m = 3. The separate theorems are `q257_false_B3`, `q262_false_B3`, `q263_false_B3` (maximal chains of two lengths in all three orders, plus the cover with a jump of 2) and `q264_false_B3`.
  - `A3.q262_false_A3`, `A3.q263_false_A3` (all three orders) and `A3.q264_false_A3`.
- **Coxeter systems, in Lean:** `A3Cox.coxA3` makes S₄ with s₁, s₂, s₃ a Coxeter system of type A₃ (`A3Cox.MX_eq`: Mathlib's `CoxeterMatrix.A 3`), and `B3Cox.coxB3` makes the subgroup of Perm(Fin 6) generated by t₀, t₁, t₂ a Coxeter system of type B₃ (`B3Cox.MX_eq`: Mathlib's `CoxeterMatrix.B 3` with the nodes numbered from the other end; `B3Cox.range_eq`, `B3Cox.card_range`: it has 48 elements). Method: the Coxeter relations give a homomorphism from Mathlib's presented group; every element of the presented group is one of 24 (resp. 48) normal-form words, by explicit braid moves and cancellations; the words have distinct images, so the map is injective ([scripts/coxeter\_presentation\_emit.py](scripts/coxeter_presentation_emit.py) writes this part).

## Earlier claims

None found. Searches covered:

- GitHub issues, code and README searches;
- DataCite (Zenodo) and indexes of AI-written preprints and results;
- the 19 citing works listed by OpenAlex, screened by title. Of these, the six closest were read in part: Ogievetsky–Poulain d'Andecy arXiv 1112.6347 and 1207.3947; Mühle–Nadeau 1803.00540; Adin–Brenti–Roichman 1106.0428; Athanasiadis–Roichman 1112.0856, which uses the palindromes only for the absolute order; and the FPSAC 2007 extended abstract.

The JCTA journal version was not read.
