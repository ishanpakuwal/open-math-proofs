# Integrality of the 1-negative type gap for subsets of weighted Hamming cubes

**AI-assisted proof (Claude)**

## The question

Doust and Weston, *Beyond trees: the metric geometry of subsets of weighted Hamming cubes* (arXiv:2404.06684, v2; Aequationes Math. 100 (2026), Paper 11), Section 7, final remarks.

Setting. For positive weights W = [w₁, …, w\_n], the weighted Hamming cube is H\_W = ∏{0, w\_k} ⊆ ℝⁿ with the ℓ₁ metric. Take an affinely independent (n+1)-point subset X = {x₀ = 0, x₁, …, x\_n} ⊆ H\_W. Reflections of H\_W are isometries, so x₀ = 0 can always be arranged. Let B̂ be the n × n 0/1 matrix whose i-th row is W⁻¹x\_i. The 1-negative type gap Γ₁(X) is the largest Γ ≥ 0 with Γ‖ξ‖₁² + 2⟨D\_X ξ, ξ⟩ ≤ 0 for every ξ with Σξ\_i = 0 (their (2.2)).

For a tree, Γ₁ = (Σ 1/w\_k)⁻¹ (Doust–Weston 2008), so (∏ w\_k)/Γ₁ is an integer. The authors write:

> Numerical experiments indicate that if X is an affinely independent (n+1)-point subset of H\_W and the weights are positive integers then (∏ w\_k) det(B̂)² / Γ₁(X) is also always an integer (and one needs the determinant factor for this to be true). It would be interesting to attach some meaning to this quantity and thereby obtain a geometric formula for the 1-negative type gap in this setting.

## Result

**Theorem.** Let G = B̂ W B̂ᵀ, where W = diag(w₁, …, w\_n). Then

  Γ₁(X) = det G / M,  where M = max over S ⊆ {1, …, n} of 1\_Sᵀ adj(G) 1\_S.

Equivalently, Γ₁(X)⁻¹ = max\_S 1\_Sᵀ G⁻¹ 1\_S. This gap formula is a special case of R. Wolf's general formula for the gap (arXiv:1008.0964, Theorem 3.5(2); see Notes), written through the Gram matrix G instead of the inverse distance matrix. Since det G = (∏ w\_k) det(B̂)², this gives

  (∏ w\_k) det(B̂)² / Γ₁(X) = max\_S 1\_Sᵀ adj(G) 1\_S.

With integer weights, G and its adjugate are integer matrices, so the quantity is an integer. This proves the numerical observation of Doust and Weston and answers the request for a meaning: it is the largest sum of a principal block of adj(B̂WB̂ᵀ). (The formula holds for any positive real weights; integrality needs integer weights.)

Tree check: for an (n+1)-point weighted tree embedded in the usual way, the formula gives back Doust and Weston's (Σ 1/w\_k)⁻¹. This was checked exactly on 9 random trees with n = 3 to 5; it was not proved by hand here.

## Proof

1. **The quadratic form.** For 0/1 values, |a − b| = a + b − 2ab. Write b\_{ik} for the entries of B̂, with b\_{0k} = 0. If Σξ\_i = 0, then
   ⟨D\_X ξ, ξ⟩ = Σ\_k w\_k Σ\_{i,j} (b\_{ik} + b\_{jk} − 2b\_{ik}b\_{jk}) ξ\_i ξ\_j = −2 Σ\_k w\_k (Σ\_i b\_{ik} ξ\_i)² = −2 ξ′ᵀ G ξ′,
   where ξ′ = (ξ₁, …, ξ\_n).
2. **The ℓ₁ norm.** If Σξ = 0, then ‖ξ‖₁ = 2 max\_T |ξ(T)| over subsets T of the points. Replacing T by its complement, one may take x₀ ∉ T, so ‖ξ‖₁ = 2 max\_S |1\_Sᵀ ξ′|.
3. **Lower bound.** Put u\_S = adj(G) 1\_S. Then G u\_S = det G · 1\_S, so the G-inner product satisfies u\_Sᵀ G ξ′ = det G · 1\_Sᵀ ξ′, and u\_Sᵀ G u\_S = det G · 1\_Sᵀ adj(G) 1\_S. By Cauchy–Schwarz in the G-inner product, (det G · 1\_Sᵀξ′)² ≤ det G · M · ξ′ᵀGξ′. Hence ‖ξ‖₁² ≤ 4M ξ′ᵀGξ′ / det G. So (det G / M)‖ξ‖₁² ≤ −2⟨D\_Xξ, ξ⟩, that is, Γ = det G / M satisfies the inequality.
4. **Upper bound.** Take S attaining M, ξ′ = u\_S and ξ₀ = −Σξ′. Then 1\_Sᵀξ′ = M, so ‖ξ‖₁ ≥ 2M. Also −2⟨D\_Xξ, ξ⟩ = 4 det G · M. Any admissible Γ therefore has 4ΓM² ≤ 4 det G · M, so Γ ≤ det G / M.

Here G is positive definite (B̂ is invertible by affine independence, their Theorem 3.4), so det G > 0 and M > 0.

## Checks (computed)

`check_gap.py` computes Γ₁ directly from the definition. It enumerates the sign patterns of ξ and solves a convex QP for each. `check_formula.py` compares it with the formula on random affinely independent X (n = 2 to 5, integer weights 1 to 5): 40 cases, 0 mismatches. Earlier runs (n = 3 and 4) reproduced the authors' integrality observation, for example N = 48 for W = [3, 2, 3] with det B̂ = 1 (the tree value would be 21).

## Lean

`lean/HammingGap.lean` (Mathlib v4.36.0, 376 lines, standard axioms only, no `sorry`, no `native_decide`, compiles in about 20 s). The definitions follow the paper:

- the points x\_i = W·x̂\_i, with x̂₀ = 0 and x̂\_i the rows of B̂ (`pt`);
- the ℓ₁ distance matrix (`D`);
- Γ₁ as the supremum of the admissible Γ ≥ 0 (`gap1`).

The hypotheses are: positive integer weights, B̂ a 0/1 integer matrix, det B̂ ≠ 0 (affine independence, by the paper's Theorem 3.4), and n ≥ 1.

- `DW.gap1_eq`: Γ₁(X) = det G / M.
- `DW.doust_weston_integer`: (∏ w\_k) det(B̂)² / Γ₁(X) = M, where M = max\_S Σ\_{i,j ∈ S} adj(G)\_{ij} (`Mmax`), an integer.
- `DW.doust_weston_integer'`: the same, stated as ∃ N : ℤ.

## Notes

- Related earlier work: R. Wolf, *On the gap of finite metric spaces of p-negative type* (arXiv:1008.0964), Theorem 3.5(2), gives a general formula for any finite space of strict p-negative type: Γ = 2/β with β = 4 max over x ∈ {0,1}^N of ⟨Bx, x⟩, where B = ⟨A⁻¹1, 1⟩⁻¹(A⁻¹1)(A⁻¹1)ᵀ − A⁻¹ and A is the p-distance matrix. Our formula has the same max-over-subsets shape, and it is the special case of Wolf's for X ⊆ H\_W, rewritten through the Gram matrix G. What is new here is that rewriting: it replaces A⁻¹ (whose denominators are not visibly controlled) by adj(B̂WB̂ᵀ), and that is what proves integrality. The proof above is self-contained and does not use Wolf's theorem.
- Earlier claims of the observation itself: none found. Searched: GitHub issues, READMEs and code (arXiv id, "negative type gap", "weighted Hamming cube"); Z. He's catalogue; MathNotSlop; open-math-swarm; OpenAlex titles; and all five OpenAlex citers of the journal version.
- Google DeepMind's Formal Papers collection has a Lean formalization of this paper (google-deepmind/formal-papers-2024, arxiv/2404.06684, Dec 2026). Its README and Lean files formalize the stated results and do not treat this observation. The journal version itself was not read.
- The proof is short: once ⟨D\_Xξ, ξ⟩ is written as a Gram form, the gap is the squared ratio of the ℓ₁ norm (a polytope norm on the zero-sum space) to the ellipsoid norm, and the polytope's extreme directions are the vectors 1\_S.
