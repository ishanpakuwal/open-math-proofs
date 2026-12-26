# Non-extendable crucial permutations have maximal length

**AI-assisted proof (Claude)**

## The question

Avgustinovich, Kitaev and Taranenko, *On five types of crucial permutations with respect to monotone patterns*, arXiv:2206.12499 (Electronic Journal of Combinatorics 30(1) (2023), P1.40), Section 9:

> **Problem 6.** Note that any non-extendable permutation of any of the five types introduced in this paper is necessarily quadrocrucial. Do non-extendable (k, ℓ)-quadrocrucial permutations, apart from the maximal (k, ℓ)-quadrocrucial permutations, exist? If so, characterize such permutations.

Definitions from the paper. Fix k, ℓ ≥ 2.
- A permutation is *(k, ℓ)-right-crucial* if it avoids the increasing pattern i_k = 12…k and the decreasing pattern d_ℓ = ℓ…21, but every extension by a new element at the right end contains i_k or d_ℓ. Left-, top- and bottom-crucial are defined the same way: the new element goes at the left end, is a new maximum, or is a new minimum.
- The five types are combinations of these. Crucial means right. Bicrucial means right and left. Top-right-crucial means right and top. Tricrucial means right, left and top. Quadrocrucial means all four.
- A permutation of a given type is *non-extendable* if inserting one new element anywhere, at any position and with any relative value, never gives a permutation of the same type.
- A permutation of a given type is *maximal* if it has the largest possible length. By Erdős–Szekeres this length is (k−1)(ℓ−1).

## Answer

**Theorem.** For every k, ℓ ≥ 2 and each of the five types, a permutation of that type is non-extendable exactly when it has length (k−1)(ℓ−1). So the answer to Problem 6 is **no**: the only non-extendable permutations are the maximal ones.

The proof combines a short observation (Lemma 1) with a known theorem of Damásdi, Keszegh, Malec, Tompkins, Wang and Zamora (Theorem 2).

## Lemma 1 (crucial properties survive insertions)

Let X be one of the four sides: right, left, top or bottom. Let σ be X-crucial, and let σ′ come from σ by inserting one element z. If σ′ still avoids i_k and d_ℓ, then σ′ is X-crucial too.

*Proof.* Take any extension τ′ of σ′ on side X, adding a new element w. Delete z from τ′. What is left, after reducing the values, is an extension τ of σ on side X by the same element w. Deleting z keeps w at the right end, at the left end, as the maximum or as the minimum, so the side is unchanged. Since σ is X-crucial, τ contains i_k or d_ℓ. Its occurrence avoids z, because z is not in τ, so the same elements form an occurrence in τ′. Hence every X-extension of σ′ contains i_k or d_ℓ. ∎

**Corollary.** Let σ have one of the five types. Inserting an element gives a permutation of the same type exactly when the result still avoids i_k and d_ℓ. So σ is non-extendable exactly when every insertion of a new element creates i_k or d_ℓ. In the language of Damásdi et al., this says σ is *(k, ℓ)-saturated*.

Conversely, a saturated permutation has all five types. Extensions on the four sides are particular insertions, so each of them creates i_k or d_ℓ. In particular, every saturated permutation is quadrocrucial. This matches the remark in the statement of Problem 6.

## Theorem 2 (Damásdi et al.)

Damásdi, Keszegh, Malec, Tompkins, Wang and Zamora, *Saturation problems in the Ramsey theory of graphs, posets and point sets*, European Journal of Combinatorics 95 (2021) 103321, arXiv:2004.06097, Theorem 5. A sequence of distinct reals is saturated if it has no increasing subsequence of length k and no decreasing subsequence of length ℓ, but inserting any new number anywhere creates one. Their theorem gives sat(k, ℓ) = (k−1)(ℓ−1). Its proof shows that **every** saturated sequence has exactly (k−1)(ℓ−1) terms, and the paper states this consequence explicitly. A second proof, by vertex labelling, is in arXiv:2312.01223, Theorem 1.

## Proof of the theorem

By the Corollary, a permutation of any of the five types is non-extendable exactly when it is saturated. By Theorem 2, a saturated permutation has length (k−1)(ℓ−1). Conversely, a permutation of length (k−1)(ℓ−1) avoiding i_k and d_ℓ cannot grow at all, by Erdős–Szekeres, so it is non-extendable of every type it has. ∎

## What is new, and what is checked

- **Proved:** the theorem above. The only new ingredient is Lemma 1, which reduces Problem 6 to a theorem published in 2021, about a year before the problem was posed. We found no place that connects the two: the crucial-permutation papers (arXiv:2206.12499, arXiv:2208.13469) and the saturation papers (arXiv:2004.06097, arXiv:2312.01223) do not cite each other. GitHub code search for "quadrocrucial" and "bicrucial" found no claim.
- **Computed:** `check_nonextendable.py` lists all quadrocrucial permutations, using the definition directly rather than RSK, for (k, ℓ) = (3,3), (4,3), (5,3), and for (4,4) and (6,3) up to one below the maximal length. For each one it tries every insertion of a new element. A permutation is non-extendable only at the maximal length, where every quadrocrucial permutation is non-extendable. The output is in `check_output.txt`, and the table below summarizes it.

| (k, ℓ) | length n | quadrocrucial | non-extendable |
|---|---|---|---|
| (3,3) | 4 (max) | 4 | 4 |
| (4,3) | 5 | 1 | 0 |
| (4,3) | 6 (max) | 25 | 25 |
| (5,3) | 6, 7 | 1, 16 | 0, 0 |
| (5,3) | 8 (max) | 196 | 196 |
| (4,4) | 7, 8 | 2, 324 | 0, 0 |
| (6,3) | 7, 8, 9 | 1, 25, 196 | 0, 0, 0 |

- **Lean:** see "Lean check" at the end.

## Lean check

File: [Crucial.lean](Crucial.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean Crucial.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** the whole theorem (`problem_6`), for all k, ℓ ≥ 2 and each of the five types, with Lemma 1 (`lemma_1`) and its corollary.
- **Assumed:** Nothing beyond Mathlib. The theorem of Damásdi et al. is proved in the file as well (`exists_insertion`), by a short labelling argument, and so is the Erdős–Szekeres bound. Permutations are represented by point sets in the plane, up to the order of the coordinates.
- **By hand only:** nothing in the theorem.
