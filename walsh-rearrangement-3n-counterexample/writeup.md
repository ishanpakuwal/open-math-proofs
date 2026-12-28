# A rearrangement with more than 3^n "homomorphism pairs"

**AI-assisted proof (Claude)**

**Source.** A. Hinrichs and J. Wenzel, \*On the non-equivalence of rearranged Walsh and trigonometric systems in L\_p\*, Studia Math. 159 (2003), no. 3, doi:10.4064/sm159-3-7; arXiv [math/0308091](https://arxiv.org/abs/math/0308091). Final remark 2.

For a permutation σ of {0, 1, 2, …} and [m] = {0, …, m − 1}, the authors consider

  B\_n^σ = {(k, l) ∈ [2^n]² : k + l ∈ [2^n], σ(k) ⊕ σ(l) = σ(k + l)},

where ⊕ is digitwise addition mod 2 (dyadic addition, XOR). The identity gives #B\_n = 3^n (pairs without carries), and so do linear and piecewise linear rearrangements. They write:

> Again we conjecture that #B\_n^σ ≤ 3^n holds for any permutation σ. … We checked this claim for n ≤ 4 and for all permutations σ of [2^n] with a computer.

**Result.** The conjecture is false for every n ≥ 5.

**Theorem.** Let σ₅ be the permutation of [32] given by

  σ₅ = (0, 27, 26, 1, 21, 6, 29, 4, 7, 30, 5, 17, 31, 11, 16, 3, 10, 25, 2, 22, 24, 12, 23, 14, 13, 20, 15, 28, 8, 19, 18, 9)

(σ₅(0) = 0, σ₅(1) = 27, …), extended by the identity on k ≥ 32. Then #B\_5^{σ₅} = 249 > 243 = 3^5. More generally, for n ≥ 5 let σ act as σ₅ on the lowest five binary digits and as the identity on the others, σ(k) = σ₅(k mod 32) + 32⌊k/32⌋. Then

  #B\_n^σ ≥ 249 · 3^{n−5} = (249/243) · 3^n > 3^n.

**Proof.** The count 249 is a finite check over 1,024 pairs. For the step from n to n + 1, add a top binary digit on which σ is the identity. Each pair (k, l) in B\_n gives three pairs in B\_{n+1}: (k, l), (k + 2^n, l) and (k, l + 2^n). For the second one, σ(k + 2^n) = σ(k) + 2^n and σ(k + l + 2^n) = σ(k + l) + 2^n, and since σ(k), σ(l) < 2^n, (σ(k) + 2^n) ⊕ σ(l) = (σ(k) ⊕ σ(l)) + 2^n. The third one is symmetric. The three copies are disjoint, so #B\_{n+1} ≥ 3·#B\_n. ∎

**Remark (growth rate, checked but not in Lean).** Using σ₅ on every block of five binary digits gives #B\_n^σ ≥ 249^{n/5} when 5 divides n: a block's 249 good pairs never produce a carry into the next block, so the blocks are independent (checked directly for n = 10: 62,001 = 249²). So the best exponent is at least log₂(249)/5 ≈ 1.5925, more than log₂ 3 ≈ 1.5850. A simulated-annealing search found no permutation of [32] with more than 249 pairs.

**What is not affected.** The same remark of the paper also conjectures that the identity maximises #A\_n^σ, the number of triples (k, l, m) with k + l − m ∈ [2^n] and σ(k) ⊕ σ(l) ⊕ σ(m) = σ(k + l − m). For σ₅, #A\_5 = 6,528 < 7,776 = 6^5, and our searches found nothing above 6^n for n ≤ 5. That conjecture, and the main question of the paper (non-equivalence for every rearrangement), are not addressed here.

**Earlier work.** No earlier claim was found (search of 28 December 2026). Web search, GitHub, DataCite and Zenodo records and several collections of AI-written results found nothing, and neither did the authors' later arXiv papers. OpenAlex lists two citing works, both read in full: T. Sanders, *On inequivalences of sequences of characters* (Studia Math. 2021, arXiv 1901.03109), which settles the paper's main question for all rearrangements but does not mention this count, and the 2026 survey arXiv 2611.09010 on Walsh analysis, which cites the paper only for the non-equivalence result. The arXiv version (v1, August 2003, the only one) was read. The journal version, published the same year, was not.

## Files

- `check.py` recounts #B\_n for n = 5, …, 8 (249, 747, 2241, 6723) and #A\_5 for σ₅.
- `lean/`: complete Lean 4 proof (Mathlib v4.36.0), standard axioms only (propext, Classical.choice, Quot.sound), no `native_decide`.
  - `HW.B n σ` is the paper's set, with `^^^` for ⊕.
  - `HW.card_B5 : (B 5 σ5).card = 249` is checked by `decide +kernel`.
  - `HW.counterexample (n) (hn : 5 ≤ n) : ∃ σ, IsPerm n σ ∧ 249 * 3^(n-5) ≤ (B n σ).card ∧ 3^n < (B n σ).card`, where `IsPerm n σ` says σ is a bijection of [2^n].
  - `HW.counterexample_perm (n) (hn : 5 ≤ n) : ∃ σ : Equiv.Perm ℕ, 3^n < (B n σ).card`, the paper's setting of a permutation of {0, 1, 2, …}.
  - `HW.not_conjecture : ¬ HW.Conjecture`.

  Run `lake exe cache get` and `lake build` in `lean/`; after Mathlib is fetched the build takes under a minute.
