# A rank-one projection that restricts to the trace on a real spin factor

**AI-assisted proof (Claude)**

## The question

E. Størmer, *A decomposition theorem for positive maps, and the projection onto a spin factor*, arXiv:1308.3332 (Math. Scand. 2016), end of Section 2. V\_{2n} ⊂ M\_{2^n} is the irreducible spin factor spanned by 1 = s\_0 and 2n anticommuting symmetries s\_1, …, s\_{2n}. P is the trace-invariant projection P(x) = 2^{-n} Σ\_j Tr(x s\_j) s\_j. A\_{2n} is the reversible Jordan algebra containing V\_{2n}.

When A\_{2n} ≅ M\_{2^{n-1}}(H)\_sa (quaternionic type), Lemma 14 and Theorem 15 work. In the other irreducible case, A\_{2n} ≅ S\_{2^n} (real symmetric matrices), the paper says:

> "In the case when A\_{2n} = S\_{2n}, the real 2^n × 2^n matrices, we have been unable to find a 1-dimensional projection p ∈ A\_{2n} such that P(p) = 2^{-n}1, so that for each minimal projection e ∈ V\_{2n} we have Tr(pe) = … = 1/2, so Tr(p.) is the trace on V\_{2n}. If n = 1, V\_2 = S\_2 = A\_1, so Tr(p.) is never a trace on A\_1. … We thus leave it as an open question whether there is n such that Tr(p.) can be a trace on V\_{2n} for a 1-dimensional projection p ∈ A\_{2n}, or even for p ∈ M\_{2^n}."

The second half, p ∈ M\_{2^n}, is already answered in the paper. The second part of Størmer's Lemma 12 exhibits the complex rank-one projection q = e\_0^{⊗n} with P(q) = 2^{-n}1, and the remark after the lemma notes that q is not in A\_{2n}. So the open part is p ∈ A\_{2n} in the real case. The paper shows the answer is no for n = 1. For n = 2 the algebra A\_4 is quaternionic (Example 17).

## Result

Størmer's question is answered by a known fact about Clifford systems that, as far as we can find, nobody has connected to it. Ferus, Karcher and Münzner (*Cliffordalgebren und neue isoparametrische Hyperflächen*, Math. Z. 177 (1981), Section 4.2(ii); English translation arXiv:1112.2780) prove the following. For a Clifford system P\_0, …, P\_m on R^{2l} with l − m − 1 ≥ 0, the focal set M\_+ = {x ∈ S^{2l−1} : ⟨P\_0x, x⟩ = … = ⟨P\_m x, x⟩ = 0} is non-empty. With k = m + 1 and N = 2l, this is the theorem below. We give a short self-contained proof. It also shows that the s\_j (j < k) need not anticommute with each other.

**Theorem.** Let k ≥ 2, and let s\_1, …, s\_k be real symmetric N×N matrices with s\_j² = 1 and s\_i s\_j = −s\_j s\_i (i ≠ j). If k − 1 < N/2, there is a real unit vector v with vᵀ s\_j v = 0 for every j. (For k = 1 the statement is false: s\_1 = 1.) The proof uses less than this: s\_k must be a symmetric involution and s\_1, …, s\_{k−1} symmetric and anticommuting with s\_k, with one of them (s\_1) an involution. They need not anticommute with each other. The Lean version is stated in this form.

**Corollary (answer to the question).** A rank-one projection p ∈ A\_{2n} with P(p) = 2^{-n}1 exists exactly when n ≡ 0 or 1 (mod 4) and n ≥ 4. Then Tr(p·) is the trace on V\_{2n}. The smallest case is n = 4.
- A\_{2n} is of real type exactly when n ≡ 0 or 1 (mod 4). This follows from the periodicity of real Clifford algebras: Cl\_{2n,0} ≅ M\_{2^n}(R) iff 2n ≡ 0, 2 (mod 8). For n ≡ 2, 3 (mod 4), Cl\_{2n,0} is a quaternionic matrix algebra.
- In the quaternionic case, A\_{2n} ≅ M\_{2^{n−1}}(H)\_sa has no rank-one projection: its minimal projections have rank 2. So the question only makes sense in the real case.
- In the real case the answer is no for n = 1 (Størmer) and yes for every n ≥ 4.
- This classification is used by hand. It is standard; see Hanche-Olsen–Størmer, *Jordan Operator Algebras*, Ch. 6.

*Proof of the corollary.* In the real case, a unitary carries A\_{2n} onto S\_{2^n}. It also carries s\_1, …, s\_{2n} to real symmetric anticommuting symmetries on R^{2^n}. Apply the theorem with N = 2^n and k = 2n; the condition 2n − 1 < 2^{n−1} holds for every n ≥ 3. Take p = vvᵀ (pulled back). Then Tr(p s\_j) = vᵀ s\_j v = 0 for j ≥ 1, so P(p) = 2^{-n} Tr(p) 1 = 2^{-n} 1. For each minimal projection e = (1 ± u)/2 of V\_{2n}, with u a unit vector in the span of the s\_j, this gives Tr(pe) = 1/2, so Tr(p·) is the normalized trace on V\_{2n}. ∎

*Proof of the theorem.*
- Let E\_± be the ±1 eigenspaces of s\_k. They are orthogonal and R^N = E\_+ ⊕ E\_−.
- s\_1 swaps them, since s\_k s\_1 y = −s\_1 s\_k y, and it is invertible. Hence dim E\_+ = dim E\_− = N/2.
- Pick a unit y ∈ E\_+. For j < k we have s\_j y ∈ E\_−.
- These vectors are orthonormal: ⟨s\_i y, s\_j y⟩ = yᵀ s\_i s\_j y. For i ≠ j this is 0, because s\_i s\_j is antisymmetric.
- Since k − 1 < N/2 = dim E\_−, there is a unit x ∈ E\_− orthogonal to all of s\_1 y, …, s\_{k−1} y.
- Put v = (x + y)/√2.
  - vᵀ s\_k v = (|y|² − |x|²)/2 = 0.
  - For j < k, s\_j y ∈ E\_− ⊥ y and s\_j x ∈ E\_+ ⊥ x, so vᵀ s\_j v = xᵀ s\_j y = 0. ∎

The bound is sharp in small cases. For N = 2, k = 2 no such v exists (the paper's n = 1 case). For N = 16, k = 9 none exists either, because then v ↦ (vᵀ s\_j v)\_j is the Hopf map S^15 → S^8 and never vanishes. Directly: write v = (x, y) in the eigenspaces of s\_9. Then vᵀ s\_9 v = 0 forces |x| = |y|. But s\_1 y, …, s\_8 y are eight orthonormal vectors in the 8-dimensional E\_−, so x ⊥ all of them forces x = 0.

## Computation (check only)

`check_construction.py` finds 2n anticommuting real symmetric Pauli strings on R^{2^n} and builds v as in the proof. It finds no such family for n = 2 and n = 3; both are quaternionic types. For n = 1 it reaches the impossible case. For n = 4 and n = 5 it gives |vᵀ s\_j v| ≤ 1.4·10⁻¹⁶. `check_n4_family.py` checks the integer n = 4 family used in Lean and finds the vector v = e\_0 + e\_5.

## Earlier claims

- The key theorem is classical: Ferus–Karcher–Münzner 1981, Section 4.2(ii), quoted above. It is not new here. The new parts are the link to Størmer's question and the explicit n = 4 example checked in Lean.

Search for an earlier answer to Størmer's question (30 December 2026):
- GitHub issues, repository READMEs and code, for the arXiv id and for the wordings of the neighbouring fields ("Clifford system", "focal set", "isoparametric", "isotropic vector for anticommuting symmetric matrices", "spin factor");
- indexes of AI-written preprints and results;
- OpenAlex: all 7 citers of the journal version. The three arXiv citers (Netzer 2609.12957, Lai 2610.37894, Dosi 2612.36727) cite the paper only for the projection itself.

Nothing found that answers the question. Not read in full: the Math. Scand. text itself (arXiv v2 read) and the Zenodo survey 25633636 (abstract only).

## Lean

Built with Lean 4.36.0 and Mathlib v4.36.0. No sorry, standard axioms only (propext, Classical.choice, Quot.sound). SpinTrace.lean compiles in a few seconds; SpinN4.lean takes about 6 to 7 minutes.

- lean/SpinTrace.lean: `SpinTrace.exists_isotropic`, the theorem above, on any finite-dimensional real inner product space E. Hypotheses: s symmetric with s∘s = id; t i symmetric with s(t i x) = −t i (s x); one t i₀ an involution; 2·|ι| < dim E. Conclusion: some v with ‖v‖ = 1, ⟪v, s v⟫ = 0 and ⟪v, t i v⟫ = 0 for all i.
- lean/SpinN4.lean: `SpinN4.stormer_question_n4`, the answer itself at n = 4.
  - It builds eight real 16×16 matrices s j as Kronecker products of X, Z, J and 1. It proves they are symmetric, square to 1 and pairwise anticommute.
  - It proves that the real matrix p = ½ v vᵀ, with v = e\_0 + e\_5, satisfies pᵀ = p, p² = p and Tr p = 1, so p is a rank-one projection. It also proves Tr(p s\_j) = 0 for every j, that is, P(p) = 2⁻⁴·1.
  - `SpinN4.p_mem_of_reversible` and `SpinN4.stormer_question_n4_mem` show that p lies in A\_8. Following Hanche-Olsen–Størmer, Størmer calls a real subspace A *reversible* when a\_1⋯a\_k + a\_k⋯a\_1 ∈ A for all a\_i ∈ A, and A\_{2n} is the reversible Jordan algebra containing V\_{2n}.
  - The key lemma `p_eq_words` writes p = (1/32) Σ ±(w + w^rev) over 16 words w in the s\_j: the empty word, twelve of length 4 and s\_0⋯s\_7 (`check_word_decomposition.py` lists them).
  - Hence p lies in every reversible real subspace of matrices containing s\_0, …, s\_7, in particular in A\_8. This file takes about 7 minutes to compile, almost all of it in `p_eq_words`.

By hand only:
- the identification of Størmer's A\_{2n} (real type) with real symmetric matrices;
- the classification by n mod 4.
