# Kashyap–Zémor Conjecture 3.1 on grain-correcting codes is true

**AI-assisted proof (Claude)**

## The question

N. Kashyap and G. Zémor, *Upper bounds on the size of grain-correcting codes*, arXiv:1302.6154 (ISIT 2013), model a magnetic track of n bit cells grouped into grains of length at most two. A grain pattern is a set E ⊆ {2, …, n} with no two consecutive integers; it turns a word x ∈ {0,1}^n into y = φ_E(x), where y_j = x_{j−1} for j ∈ E and y_j = x_j otherwise. Let Φ_t(x) be the set of words φ_E(x) with |E| ≤ t.

**Conjecture 3.1.** For all n, t and every x ∈ {0,1}^n,

  Σ_{y ∈ Φ_t(x)} 1 / |Φ_t(y)| ≥ 1.

So w_t(x) = 1/|Φ_t(x)| is a fractional covering, and every t-grain-correcting code satisfies M(n, t) ≤ Σ_x 1/|Φ_t(x)| (their bound (12)). The authors proved it for t = 1, 2, 3 by case analysis and suggested (Section 3.3) proving the average inequality Σ_{y∈Φ_t(x)} |Φ_t(y)| ≤ |Φ_t(x)|². Later papers (Gabrys–Yaakobi–Dolecek, arXiv:1307.7087; Fazeli–Vardy–Yaakobi, arXiv:1401.6496) still cite the general case as open, with t ≤ 3 known.

## Result

**Theorem.** Conjecture 3.1 holds for all n and t. Consequently every t-grain-correcting code C of length n has |C| ≤ Σ_x 1/|Φ_t(x)|.

Both statements are proved in Lean 4 with Mathlib, with nothing assumed (`GrainCodes.lean`).

The stronger Conjecture 4.1 of the same paper (weights 1/V(ω(x′), t)) is not addressed.

## Proof

**Step 1 (derivative model; in the paper).** Let S = supp(x′) = {j : x_{j−1} ≠ x_j}. A position j ∈ E changes x only when j ∈ S, and E ↦ φ_E(x) is injective on patterns inside S (at j in one pattern but not the other, the two images differ). So |Φ_t(x)| = |I_t(S)|, where I_t(S) is the family of subsets of S with no two consecutive elements and at most t elements. For E ∈ I_t(S) the derivative of y = φ_E(x) has support

  S_E = {i : (i ∈ S, i ∉ E, i−1 ∉ E) or (i−1 ∈ E, i ∉ S)}  (positions below n+1).

That is, each j ∈ E removes j, and toggles j+1.

**Step 2 (the average inequality, by an injection).** We show

  Σ_{E ∈ I_t(S)} |I_t(S_E)| ≤ |I_t(S)|²,

by an injective map (E, F) ↦ (E′, F′) from pairs with E ∈ I_t(S), F ∈ I_t(S_E) into I_t(S) × I_t(S). The only elements of F outside S are the new positions j+1 with j ∈ E, j+1 ∉ S. For each such j with j+1 ∈ F:

- (case 1) if j−1 ∈ F and j−1 ∈ S: in E replace j by j−1, and delete j+1 from F;
- (case 2) otherwise: in F replace j+1 by j.

All other elements stay. One checks that E′ and F′ are subsets of S with no two consecutive elements, |E′| = |E| and |F′| ≤ |F| (so the bound t is kept).

Injectivity: E and F are disjoint, and E′ ∩ F′ is exactly the set of "marks": the c = j−1 of case 1 and the c = j of case 2. A mark c is of case 1 exactly when c+1 ∈ S (in case 2, c+1 = j+1 ∉ S; in case 1, c+1 = j ∈ E ⊆ S). So from (E′, F′) and S one recovers every mark and its case, and hence E and F:

- E = (E′ minus case-1 marks c) plus c+1 for each case-1 mark;
- F = (F′ minus case-2 marks c) plus c+1 for each case-2 mark, plus c+2 for each case-1 mark.

**Step 3 (Cauchy–Schwarz, the paper's own reduction).** With N = |Φ_t(x)| and a_y = |Φ_t(y)| > 0, Step 2 says Σ_y a_y ≤ N², and N² = (Σ_y 1)² ≤ (Σ_y a_y)(Σ_y 1/a_y). Hence Σ_y 1/a_y ≥ 1.

**Code bound.** If C corrects t grain errors, the sets Φ_t(c), c ∈ C, are disjoint, so |C| ≤ Σ_{c∈C} Σ_{y∈Φ_t(c)} w_t(y) ≤ Σ_y w_t(y).

## What Lean checks

`GrainCodes.lean` (Lean 4.36, Mathlib v4.36; about 460 lines; compiles with no `sorry`; axioms propext, Classical.choice, Quot.sound only). Positions are 0-indexed, so patterns are subsets of {1, …, n−1}.

- `Grain.patterns`, `Grain.phi`, `Grain.Phi`: the paper's E_{n,t}, φ_E and Φ_t, stated literally on words `Fin n → Bool`.
- `Grain.conjecture_3_1 (t) (x) : 1 ≤ ∑ y ∈ Phi t x, 1 / (Phi t y).card` (over ℝ).
- `Grain.GrainCorrecting`, `Grain.code_bound`: |C| ≤ Σ_x 1/|Φ_t(x)| for every t-grain-correcting code.
- `Grain.key`: the inequality of Step 2, via `Grain.inj` (the injection, with decoding lemmas `decodeE`, `decodeF`, `key1`, `key2`).
- `Grain.card_Phi`, `Grain.D_phi`: Step 1.

## Computer checks

- `check_conjecture.c`: brute force from the definitions, n = 8, 10, 12, 14 and t = 1 to 6. The conjecture and the average inequality never fail; the minimum sum is exactly 1. Many y ∈ Φ_t(x) have |Φ_t(y)| > |Φ_t(x)|, so no termwise argument works.
- `check_injection.py`: builds the injection for every S ⊆ {1, …, m}, m = 8, 11, 13, and checks validity and injectivity directly (16,413,466 pairs at m = 13).
- Output in `check_output.txt`.

## Earlier work

The paper proves t = 1, 2, 3. Its journal version is N. Kashyap and G. Zémor, IEEE Transactions on Information Theory 60(8), 4699–4709, 2014 (doi 10.1109/TIT.2014.2329008). We read the full text of that version from the first author's web page (it carries the 2014 IEEE copyright line). It still states the claim as Conjecture III.1, proved only for t = 1, 2, 3 through its Theorem IV.1, and lists it as open in Section VII.

Later papers still describe the general case as conjectured. Cullina and Kiyavash (arXiv:1405.1464, Section III.C) write that Kashyap and Zémor "conjectured an extension for larger numbers of errors". Fazeli, Vardy and Yaakobi (arXiv:1401.6496) mention the result only for r = 1, 2, 3. Gabrys, Yaakobi and Dolecek (arXiv:1307.7087) and Sharov and Roth (ISIT 2014) improve the bounds by other means. From its abstract, Sharov and Roth's paper does not address the conjecture; we did not read its full text.

We searched arXiv, the web, GitHub (repositories, issues) and DataCite/Zenodo for later proofs or claims, in December 2026, and found none.
