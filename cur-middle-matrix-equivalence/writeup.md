# The two CUR middle matrices agree exactly when the two CUR products agree

**AI-assisted proof (Claude)**

## Source

K. Hamm and L. Huang, *CUR decompositions, approximations, and perturbations*, arXiv:1903.09698 (v2, April 2019), end of Section 4.3. The same text is in the published version, *Perspectives on CUR decompositions*, Appl. Comput. Harmon. Anal. (2020), arXiv:1907.12668, end of Section 5:

> "Evidently, if U† = C†AR†, then CU†R = CC†AR†R. Does the converse always hold? Note that if rank(U) = rank(A), then the converse is true by Theorem 5.5 because both quantities are A. However, to show that it holds in general, one must determine if it holds in the case that A ≠ CU†R. At the moment, we leave this as an open question; however, numerical experiments give evidence that it is possibly true."

Setting: A ∈ K^{m×n} (K = ℝ or ℂ), index lists I ⊆ [m] and J ⊆ [n] (repeats allowed), C = A(:, J), R = A(I, :), U = A(I, J). † is the Moore–Penrose pseudoinverse.

## Result

**Theorem.** For every A, I and J, U† = C†C · U† · RR†. Consequently

U† = C†AR†  ⟺  CU†R = CC†AR†R,

so the answer to the question is yes, with no rank condition.

## Proof

1. **C†C U† = U†.** Let S_I be the row-selection matrix, so that U = S_I C. Then U* = C* S_I*, so range(U*) ⊆ range(C*). We have range(U†) = range(U*), and C†C is the orthogonal projector onto range(C*). Hence C†C U† = U†.

2. **U† RR† = U†.** Let T_J be the column-selection matrix, so that U = R T_J. Then range(U) ⊆ range(R). Also null(U†) = range(U)^⊥ ⊇ range(R)^⊥, and I − RR† is the orthogonal projector onto range(R)^⊥. So U†(I − RR†) = 0, that is, U† RR† = U†.

3. Combining the two steps, U† = C†C U† RR† = C† (CU†R) R†.

Now suppose CU†R = CC†AR†R. Then U† = C†(CC†AR†R)R† = (C†CC†) A (R†RR†) = C†AR†. The other direction is the one the authors already noted: multiply U† = C†AR† by C on the left and by R on the right. ∎

Remark. Step 3 shows that the map M ↦ CMR is injective on matrices M with range(M) ⊆ range(C*) and range(M*) ⊆ range(R). Both U† and C†AR† belong to that class, and this is the whole reason the converse holds.

## Checks (verify.py, verify_output.txt)

- Exact rational arithmetic (sympy), 150 random integer matrices of low rank, with random index lists that may repeat entries. The identity U† = C†C U† RR† holds in every case, and the two conditions agree in every case. In 72 of these cases U† ≠ C†AR†, and in each of them the two products also differ.
- Complex floating point, 2,000 random cases (1,107 of them with U† ≠ C†AR†). Same outcome.

## What was read, earlier claims, what stays open

- Read: arXiv:1903.09698 v2, Section 4, and the arXiv version of the ACHA paper (1907.12668), Section 5, where the question is still stated as open. The journal typeset version was not read.
- No earlier answer found. Searches covered: GitHub issues and pull requests for both arXiv ids (0 hits), Zenodo, and a web search for the question. The companion paper arXiv 1908.08101 (Perturbations of CUR decompositions) does not mention the question.
- This answers the question completely. It is an elementary result.

## Lean check

`CurMiddle.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound).

**Checked in Lean, with nothing assumed.** It works over ℝ or ℂ (any `RCLike` field), for any index maps I and J, with repeats allowed. The pseudoinverse is defined by the four Penrose equations (`CUR.IsPinv`).

- `CUR.key_identity`: U† = C†C U† RR†.
- `CUR.answer`: U† = C†AR† if and only if CU†R = CC†AR†R.

The proof follows Steps 1–3. The range arguments become the identities C†C Uᴴ = Uᴴ and Uᴴ RR† = Uᴴ.

**Not in Lean.** That the pseudoinverse exists (via SVD) is not formalised. The theorems hold for any matrices that satisfy the Penrose equations. The numerical checks in `verify.py` are not in Lean either.
