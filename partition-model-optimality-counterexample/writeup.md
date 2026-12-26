# Partition models are not always optimal: a counterexample to the Montúfar–Rauh conjecture

**AI-assisted proof (Claude)**

**Source.** G. Montúfar, J. Rauh, *Scaling of model approximation errors and expected entropy distances*, Kybernetika 50(2) (2014) 234–245 (arXiv:1207.3399), Section 4:

> "We conjecture that partition models are optimal among all (closures of) exponential families in the following sense: For any exponential family E there is a partition model M of the same dimension such that ⟨D(p‖E)⟩ ≥ ⟨D(p‖M)⟩, when p ∼ Dir(a, …, a)."

Here D(p‖E) = inf_{q∈E} D(p‖q) (Kullback–Leibler divergence), ⟨·⟩ is the expectation over the symmetric Dirichlet prior, and a partition model of dimension k is the set of distributions that are constant on each block of a partition of [N] into k + 1 blocks. The paper notes that the case k = 0 is true. The open-problems catalog (10m-u/open-problems-catalog, question 999) lists it as open as of 5 Oct 2026.

## Result

The conjecture is false, already for N = 3 and k = 1. Let

  E_M = { q_t = (1, M t, t²)/(1 + M t + t²) : t > 0 },

the one-dimensional exponential family on {1, 2, 3} with sufficient statistic T = (0, 1, 2) and reference measure ν = (1, M, 1). The dimension-1 partition models on [3] are the three models with blocks {i}, {j, k}, and by symmetry they all have the same expected divergence

  ⟨D(p‖M)⟩ = (2/3) (ψ(a+1) − ψ(2a+1) + log 2)   (ψ = digamma).

**Theorem.**
1. For a = 1, that is p uniform on the simplex, and M = 1.28: ⟨D(p‖E_M)⟩ ≤ 0.1215813 < 0.1287648 = (2/3)(log 2 − 1/2) = ⟨D(p‖M)⟩.
2. For a = 0.05 (M = 6.4): ⟨D(p‖E_M)⟩ ≤ 0.38261 < 0.41271. For a = 0.01 (M = 33): ⟨D(p‖E_M)⟩ ≤ 0.14411 < 0.45137.
3. For every sufficiently small a > 0 there is an M for which ⟨D(p‖E_M)⟩ < ⟨D(p‖M)⟩.

Numerically (high-accuracy quadrature and Monte Carlo, quad_output.txt) the inequality fails for every a tested, from 0.01 to 5. The margin shrinks roughly like 1/a² as a grows, so the conjecture is probably false for every a > 0, but this is proved only for the values above and for small a.

## Proofs

*Partition models.* For blocks {1}, {2,3}, D(p‖M) = p₂ log p₂ + p₃ log p₃ − p_B log(p_B/2) with p_B = p₂ + p₃. Under Dir(a,a,a), E[p_i log p_i] = (ψ(a+1) − ψ(3a+1))/3, and p_B ∼ Beta(2a, a) gives E[p_B log p_B] = (2/3)(ψ(2a+1) − ψ(3a+1)). Adding up gives the formula above. This is exact.

*Part 1 (a = 1), certify_uniform.py.* Split the simplex into n² = 40,000 congruent triangles. On each triangle c fix one member q⁽ᶜ⁾ ∈ E_M; the script uses the member whose mean of T matches the centroid, but any choice is valid. For p ∈ c we have D(p‖E_M) ≤ Σ_j p_j log p_j − Σ_j p_j log q⁽ᶜ⁾_j. Integrating against the uniform density 2:

  ⟨D(p‖E_M)⟩ ≤ E[Σ p_j log p_j] + Σ_c Σ_j (−log q⁽ᶜ⁾_j) · 2·area(c)·centroid_j(c),

with E[Σ p_j log p_j] = ψ(2) − ψ(4) = −5/6, because ∫_c p_j dA = area(c)·centroid_j(c) exactly. The finite sum is evaluated in interval arithmetic (mpmath.iv), giving [0.12158121948…, 0.12158121948…].

*Part 2 (small a), certify_small_a.py.* Let R_i = {p_i is the largest coordinate} and use the fixed member q⁽ⁱ⁾ = q_t with t = e^{−L}, 1, e^{L} on R_1, R_2, R_3. By exchangeability, E[1_{R_i} p_i] = μ/3 and E[1_{R_i} p_j] = (1 − μ)/6 for j ≠ i, where μ = E[max_j p_j]. Since −log q ≥ 0, μ ≤ 1 and μ ≥ E[Σ p_j²] = (a+1)/(3a+1) (because max_j p_j ≥ Σ p_j²), we get

  ⟨D(p‖E\_M)⟩ ≤ ψ(a+1) − ψ(3a+1) − (1/3) Σ\_i log q⁽ⁱ⁾\_i − ((1 − μ\_lo)/6) Σ\_{i≠j} log q⁽ⁱ⁾\_j,  μ\_lo = (a+1)/(3a+1).

This is evaluated in interval arithmetic for (a, M, L) = (0.05, 6.4, 3.85) and (0.01, 33, 7).

*Part 3.* As a → 0, the bound in Part 2 tends to −(1/3) Σ_i log q⁽ⁱ⁾_i (because ψ(a+1) − ψ(3a+1) → 0 and μ_lo → 1). Taking L = 2 log M and M large (so M e^{−L} = 1/M → 0), q⁽¹⁾₁, q⁽²⁾₂, q⁽³⁾₃ all tend to 1, so this limit can be made as small as we like. Meanwhile ⟨D(p‖M)⟩ → (2/3) log 2. ∎

## Remarks

* Why it fails: a curved one-parameter family can pass close to all three vertices of the simplex, while a two-block partition model contains only one vertex. For small a the Dirichlet mass sits near the vertices, so the curve wins by a wide margin. For a ≥ 1 the advantage is a subtler curvature effect, with M slightly above 1.
* The related conjecture quoted next to it in the paper (worst-case divergence, max_p D(p‖E) ≥ max_p D(p‖M)) is a different statement and is not addressed here.
* Only the three partition models of dimension 1 compete when N = 3. The example therefore also answers the catalog's phrasing ("does some such M satisfy ⟨D(p‖M)⟩ ≤ ⟨D(p‖E)⟩", for every N, a > 0 and k): no, for N = 3, k = 1 and these a.

## Earlier claims

None found: GitHub code search, Zenodo and web searches found no discussion, and the catalog's 5 Oct 2026 check found no resolution. The Kybernetika version states the conjecture unchanged, and the arXiv version (v2, 2013) has the same wording.

## Lean check

`PartitionModel.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound).

* **Checked:** the conjecture is false (`conjecture_false`), through a uniform form of Part 3: for M = 100 and every 0 < a ≤ 10⁻¹⁶, the family E_M has strictly smaller expected divergence under Dir(a, a, a) than every two-block partition model (`partition_models_not_optimal`). The Dirichlet prior, the Kullback–Leibler divergence, the infimum over the model, exponential families and partition models are all defined in the file.
* **Assumed:** nothing.
* **Convention:** expectations are Lean's lower integrals `∫⁻` of [0, ∞]-valued functions. For measurable functions, as here, these are the usual integrals; that the infimum is measurable is not proved in the file.
* **By interval arithmetic scripts:** Part 1 (the uniform prior, a = 1) and Part 2 (a = 0.05 and a = 0.01). The exact digamma formula for the partition models is by hand; the Lean proof does not need it.
