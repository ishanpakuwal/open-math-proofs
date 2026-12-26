# The flag Eulerian polynomial of the quotient Z_α ≀ S_n / H factors (Hedmark–Hettle–Olsen, Conjecture 4.1)

**AI-assisted proof (Claude)**

## The question

D. Hedmark, C. Hettle and M. Olsen, *Flag descents and Eulerian polynomials for wreath product quotients*, arXiv:1611.06259 (2016), Section 4.

A coloured permutation is w = w_1^{c_1} ⋯ w_n^{c_n}, where w ∈ S_n and c_i ∈ Z_α = {0 < 1 < ⋯ < α−1}. Its flag descent number is

  fdes(w) = α·#{i : c_i = c_{i+1}, w_i > w_{i+1}} + α·#{i : c_i < c_{i+1}} + c_1.

The authors study

  F_n^α(x) = Σ x^{fdes(w)}, summed over all coloured permutations with last colour c_n = 0

(coset representatives of Z_α ≀ S_n modulo the scalar subgroup H). They prove that F_n^α is palindromic and ask the following:

* **Conjecture 4.1.** F_n^α(x) is unimodal (and palindromic).
* **Question 4.2.** Give a combinatorial (or inductive) proof of the observed identity F_{2k+1}^2(x) = (1+x)^{2k} A_{2k+1}(x), where A_n is the Eulerian polynomial.
* **Question 4.3.** Is there a recurrence for the coefficients F(n, α, k) of F_n^α?
* **Question 4.4.** Can unimodality be proved via real-rootedness for certain α?

## Result

**Theorem.** For all n ≥ 1 and α ≥ 1,

  F_n^α(x) = A_n(x) · (1 + x + ⋯ + x^{α−1})^{n−1},

where A_n(x) = Σ_{w∈S_n} x^{des(w)}.

**Corollaries.**
1. **Conjecture 4.1 holds.** F_n^α has log-concave, palindromic coefficients with no internal zeros, so it is unimodal. A_n is real-rooted, so its coefficients are log-concave, and 1 + ⋯ + x^{α−1} has log-concave coefficients with no internal zeros. A product of such polynomials is again of this kind, and a product of palindromic polynomials is palindromic.
2. **Question 4.2.** For α = 2 the theorem gives F_n^2(x) = (1+x)^{n−1} A_n(x) for every n, not only odd n. The proof below is a direct "balls in boxes" bijection, of the kind the authors suggested via Petersen's barred permutations.
3. **Question 4.3.** The coefficients are explicit: F(n, α, k) = Σ_j A(n, j)·[x^{k−j}](1 + ⋯ + x^{α−1})^{n−1}, where A(n, j) are the Eulerian numbers. Any recurrence for A(n, j), such as A(n, j) = (j+1)A(n−1, j) + (n−j)A(n−1, j−1), transfers through this convolution.
4. For α ≥ 3, F_n^α (n ≥ 2) is not real-rooted, because it has the non-real roots of 1 + ⋯ + x^{α−1}. For α = 2 it is real-rooted. This matches the authors' remark that it is real-rooted "in certain cases", and answers their **Question 4.4** (can real-rootedness give unimodality for certain α?): yes for α ≤ 2, where F_n^α is real-rooted, and no for α ≥ 3, where it is not. Unimodality holds for every α anyway, by Corollary 1.

## Proof

By Carlitz's identity, Σ_{m≥0} (m+1)^n x^m = A_n(x)/(1−x)^{n+1}. So it suffices to show

  Σ_{m≥0} (m+1)^n x^m = Σ_{(w,c): c_n=0} x^{fdes(w,c)} / ((1−x)^2 (1−x^α)^{n−1}),   (∗)

because then F_n^α(x) = A_n(x)(1−x^α)^{n−1}/(1−x)^{n−1}.

The left side of (∗) counts pairs (m, h) with h : [n] → {0, 1, …, m}. Equivalently, it counts functions h : [n] → Z_{≥0} together with a slack s = m − max h ≥ 0.

**The bijection.** Given h, define:

* w ∈ S_n: the letters 1, …, n listed by increasing value of h, with ties broken by increasing letter. Put v_i = h(w_i), so v_1 ≤ v_2 ≤ ⋯ ≤ v_n.
* colours c_i = (v_n − v_i) mod α ∈ Z_α. So c_n = 0.
* gaps e_i = v_{i+1} − v_i ≥ 0 (1 ≤ i ≤ n−1), the start v_1 ≥ 0, and the slack s = m − v_n ≥ 0.

Then e_i ≡ c_i − c_{i+1} (mod α). Put g_i := (c_i − c_{i+1}) mod α + α·[c_i = c_{i+1} and w_i > w_{i+1}]. Then e_i ≥ g_i and e_i ≡ g_i (mod α):

* If c_i ≠ c_{i+1}, then e_i ≢ 0, so e_i ≥ (c_i − c_{i+1}) mod α = g_i.
* If c_i = c_{i+1}, then e_i ≡ 0. Here e_i = 0 means v_i = v_{i+1}, which by the tie-break forces w_i < w_{i+1}. So when w_i > w_{i+1} we have e_i ≥ α = g_i.

Write e_i = g_i + α t_i with t_i ≥ 0. Conversely, any coloured permutation (w, c) with c_n = 0, any t_1, …, t_{n−1} ≥ 0, any v_1 ≥ 0 and any s ≥ 0 give a function h (set h(w_i) = v_i, with v_{i+1} = v_i + g_i + α t_i) and an m = v_n + s. Applying the map above to this h returns (w, c, t, v_1, s):

* The values are non-decreasing along w.
* Equal values occur only when g_i + α t_i = 0, which needs c_i = c_{i+1} and w_i < w_{i+1}. So the tie-break order is respected.
* (v_n − v_i) mod α = Σ_{j≥i} (c_j − c_{j+1}) mod α = c_i − c_n = c_i, so the colours are recovered.

Hence the map is a bijection, and

  Σ_m (m+1)^n x^m = Σ_{(w,c)} x^{Σ g_i} · 1/(1−x) · 1/(1−x^α)^{n−1} · 1/(1−x),

where the two factors 1/(1−x) come from v_1 and s, and 1/(1−x^α)^{n−1} from t_1, …, t_{n−1}.

**The exponent is fdes.** Since (c_i − c_{i+1}) mod α = c_i − c_{i+1} + α[c_i < c_{i+1}], the sum telescopes:

  Σ_i g_i = c_1 − c_n + α#{i : c_i < c_{i+1}} + α#{i : c_i = c_{i+1}, w_i > w_{i+1}} = fdes(w, c),

using c_n = 0. This proves (∗) and the theorem. ∎

## Checks (`check.py`, output in `check_output.txt`)

* The identity F_n^α = A_n·(1 + ⋯ + x^{α−1})^{n−1}, palindromicity and log-concavity, computed by brute force from the definition: α = 1, 2 with n ≤ 7; α = 3 with n ≤ 6; α = 4, 5 with n ≤ 5.
* The bijection's invariants (the minimal top value equals fdes, and the slack in the gaps is a multiple of α), for α = 2, 3, n = 3, 4 and m ≤ 4.

## Earlier claims

No resolution was found. Searches covered: web searches for the paper, the identity and the conjecture; GitHub code search (authors, arXiv number, "flag descent"); Zenodo; the 10m-u open-problems catalog (not listed); and the 2020 colored-quasisymmetric-function paper of Moustakas (arXiv:2003.07879, which does not treat the fixed-last-colour quotient). As far as we can tell, the paper is unpublished (arXiv v1 only).

## Lean check

`FlagEulerian.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound).

* **Checked:** the factorisation F_n^α = A_n · (1 + x + ⋯ + x^(α−1))^(n−1) for all n and α (`factorisation`), Conjecture 4.1, that is palindromic and unimodal (`conjecture`), and the Question 4.2 identity for every n (`question_4_2`). In the file the symmetric group has degree n + 1.
* **Assumed:** nothing. Unimodality of the Eulerian polynomials is proved in the file, from their recurrence.
* **By hand:** log-concavity in Corollary 1 and the real-rootedness remarks in Corollary 4. They are not needed for the conjecture.

The Lean proof of the factorisation is shorter than the one above. Fix the permutation w and sum over the colours only. Given c_(i+1), as c_i runs over Z_α the exponent contributed by position i runs once through 0, …, α−1 if w_i < w_(i+1), and once through 1, …, α if w_i > w_(i+1). So the colours of a fixed w already sum to x^des(w) · (1 + x + ⋯ + x^(α−1))^(n−1), and Carlitz's identity is not needed.
