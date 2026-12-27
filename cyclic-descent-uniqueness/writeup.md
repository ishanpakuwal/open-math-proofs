# A unique cyclic descent map does not force two descent values

**AI-assisted proof (Claude)**

## The question

R. M. Adin, S. Elizalde and Y. Roichman, *Cyclic descents for near-hook and two-row shapes*, European J. Combin. 79 (2019) 152–178; arXiv:1801.00044.

For a skew shape λ/µ with n cells, a cyclic descent map (their Definition 1.3) is a map cDes : SYT(λ/µ) → 2^[n] with two properties:
- (i) cDes(T) ∩ [n−1] = Des(T);
- (ii) the multiset {{cDes(T)}} is closed under cyclic rotation modulo n.

Their Definition 3.1 is a cyclic extension (cDes, φ). It asks instead for a bijection φ with cDes(φT) = 1 + cDes(T), together with the non-Escher axiom ∅ ≠ cDes(T) ≠ [n]. For both definitions, cDes is determined by deciding, for each T, whether n ∈ cDes(T). The argument below uses only rotation-closure (ii), so it holds under both definitions. Under Definition 3.1, the map found below comes with the bijection φ described there. Let D(λ/µ) = {|Des(T)| : T ∈ SYT(λ/µ)}. Their Lemma 3.3 says: if D(λ/µ) = {k−1, k}, then cDes is unique.

> **Problem 7.4.** By Lemma 3.3, the condition D(λ/µ) = {k−1, k} is sufficient for the uniqueness of a cyclic descent map for λ/µ. Is it also necessary?

## Answer

**No.** The rectangle λ = (3,3) has three descent values, D = {1, 2, 3}, and yet exactly one cyclic descent map. So do its transpose (2,2,2), with D = {2,3,4}, and the rectangles (4,4) and (2,2,2,2), with D = {1,2,3,4} and {3,4,5,6}.

### Hand proof for λ = (3,3), n = 6

The five tableaux and their descent sets (i is a descent when i+1 is in a lower row):

| T | rows | Des(T) |
|---|---|---|
| T₁ | 123 / 456 | {3} |
| T₂ | 124 / 356 | {2,4} |
| T₃ | 125 / 346 | {2,5} |
| T₄ | 134 / 256 | {1,4} |
| T₅ | 135 / 246 | {1,3,5} |

So D = {1, 2, 3}.

**Key observation.** By (ii), and equally under Definition 3.1 since φ shifts cDes cyclically, every rotation class of subsets of [6] is hit equally often by cDes. So if J occurs as some cDes(T), every rotation of J occurs equally often.

1. **T₁.** cDes(T₁) is {3} or {3,6}. If it were {3}, all six singletons {1}, …, {6} would occur, which needs six tableaux. So cDes(T₁) = {3,6}.
2. **T₅.** cDes(T₅) is {1,3,5} or {1,3,5,6}. The second has six rotations, which again needs six tableaux. So cDes(T₅) = {1,3,5}.
3. **T₂.** The rotation {2,4,6} of {1,3,5} must then also occur. Only T₂, with cDes(T₂) = {2,4,6}, can supply it.
4. **T₃ and T₄.** {3,6} has rotation class {{1,4},{2,5},{3,6}}. With T₁ already at {3,6}, the sets {1,4} and {2,5} must each occur exactly once. The only remaining choices are T₄ ↦ {1,4} and T₃ ↦ {2,5}. Adding 6 to either would create a set such as {2,5,6} or {1,4,6}, whose rotation class has six members, which is impossible with the remaining tableaux.

So there is exactly one cyclic descent map:
- cDes = ({3,6}, {2,4,6}, {2,5}, {1,4}, {1,3,5});
- φ cycles T₁ → T₄ → T₃ → T₁ (that is, {3,6} → {1,4} → {2,5}) and swaps T₂ ↔ T₅.

The cyclic descent numbers are not constant here (2 and 3), unlike in the setting of Lemma 3.3. ∎

## Computations

- [brute_force_maps.py](brute_force_maps.py) enumerates all 2^{#SYT} choices of "n ∈ cDes(T) or not" and counts those that satisfy the rotation balance and non-Escher conditions. Results ([brute_force_output.txt](brute_force_output.txt)):
  - exactly 1 map for each of (3,3), (2,2,2), (4,4) and (2,2,2,2);
  - 4 maps for a control shape, (3,3,3)/(2), which has D = {2,3,4}.
- [survey.py](survey.py) covers all 12,193 non-ribbon skew shapes inside a 5 × 5 box with at most 10 cells ([survey_output.txt](survey_output.txt)). Its method: the fibre sizes f(J) = #{T : cDes(T) = J} are unique for every cyclic descent map (Adin–Reiner–Roichman), and the map is unique exactly when no descent class D has both f(D) > 0 and f(D ∪ {n}) > 0. The result: the cyclic descent map is unique **exactly** when
  - D(λ/µ) has at most two values, or
  - λ/µ is (a translate of) the rectangle 2×3, 3×2, 2×4 or 4×2.
- Larger rectangles in this range (2×5, 5×2, 3×3) already have more than one map.

**Conjecture (from the data).** For non-ribbon skew shapes, the cyclic descent map is unique if and only if |D(λ/µ)| ≤ 2 or λ/µ is a 2×3, 2×4, 3×2 or 4×2 rectangle.

## Earlier claims

We found none. GitHub code search on the arXiv id and on "cyclic descent map" unique found nothing relevant. Brice Huang's follow-up on cyclic descents for general skew shapes (arXiv:1808.04918) does not address Problem 7.4. We have not seen the journal version's final problem list.

## Status

- The negative answer to Problem 7.4 is proved by hand: the (3,3) argument above.
- The classification of exceptions is only conjectured, supported by the survey.
- Lean: see "Lean check" at the end.

## Lean check

File: [CyclicDescent33.lean](CyclicDescent33.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean CyclicDescent33.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** the counterexample of shape (3,3): its tableaux have the three descent numbers 1, 2 and 3 (`descent_numbers`), and the cyclic descent map is still unique (`existsUnique_map`, `existsUnique_extension`).
- **Assumed:** Nothing beyond Mathlib.
- **By hand only:** the other shapes in the survey. The classification is only conjectured.
