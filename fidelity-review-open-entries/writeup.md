# The open entries in the fidelity tables of Liang et al. (2019) all hold

**AI-assisted proof (Claude)**

**Lean status:** complete for every entry we claim (F\_C, F\_N and F\_A, on density matrices). The F\_AM entry was already settled by Hästö (2002) and is not part of our claim or of the Lean file.

Source: Y.-C. Liang, Y.-H. Yeh, P. E. M. F. Mendonça, R. Y. Teh, M. D. Reid, P. D. Drummond,
"Quantum fidelity measures for mixed states", Rep. Prog. Phys. 82, 076001 (2019), arXiv:1810.08034.
Tables 3, 5 and 6 mark several properties of candidate fidelities with "?" ("no counterexample has
been found"); Sec. 5 says they ran at least 2,000 optimisations per dimension d = 2..10 and "are
inclined to conjecture that these properties are indeed valid".

This is a mathematical statement about matrices (no claim about nature).

Notation (the paper's): ρ, σ density matrices on C^d, ⟨A,B⟩ = tr(A\*B), ‖A‖ = ⟨A,A⟩^{1/2}.
- F\_N = tr(ρσ) + √(1−trρ²) √(1−trσ²)
- F\_C = (1−r)/2 + (1+r)/2 · F\_N, with r = 1/(d−1)
- F\_A = [tr(√ρ √σ)]²
- F\_AM = 2 tr(ρσ)/(trρ² + trσ²)

## The open entries, quoted

From arXiv:1810.08034v2 as extracted to text (table cells read column by column):
- Table 3 ("Summary of the concavity properties ... A question mark ? indicates that no counterexample
  has been found"), columns "Separate | Joint": row `FC  ?  ?`; row `FA  ? [24] | ×‡* [24]` (an asterisk
  "means that the square root of the measure satisfies the property", so "?" here is for F\_A itself).
- Table 5 ("behavior of fidelity measures under quantum operations"), columns
  "Partial trace | Projection | General": row `FN  × [20] | ? | ×`; row `FC  ×‡ | ? | ×`.
- Table 6 ("Metric properties for some functionals of the fidelity measures"), columns
  "arccos[√F] | √(1−√F) | √(1−F)": row `FC  ? | ? | √‡`; row `FAM  ×‡ | ×‡ | ?`; row `FA  ? | √[34] | √‡`.
- Sec. 5: "despite much effort, the validity of a few desired properties of various candidate fidelity
  measures remains unknown (see Table 3, Table 5 and Table 6 for details)".

## Results (every "?" entry is true)

| Table, entry | Status | Proof |
|---|---|---|
| T3, F\_C separate and joint concavity | true | 1 |
| T3, F\_A separate concavity | true | 3 |
| T5, F\_N and F\_C under projective measurement | true (any pinching) | 2 |
| T6, F\_C: arccos√F and √(1−√F) are metrics | true | 4 |
| T6, F\_A: arccos√F is a metric | true | 5 |
| T6, F\_AM: √(1−F) is a metric | true, already known (Hästö 2002; not part of our claim) | 6 |

### 1. F\_C is jointly concave
F\_C = α + (1−α) F\_N with α = (d−2)/(2(d−1)) ≥ 0 and 1−α > 0. F\_N is jointly concave (the paper's
Table 3, ref. [20]). A positive affine image of a jointly concave function is jointly concave, and
joint concavity gives separate concavity.

### 2. F\_N and F\_C do not decrease under a projective measurement
Let P be the measurement map ρ ↦ Σ\_i Π\_i ρ Π\_i (rank-one Π\_i, or any complete set of orthogonal
projections). On matrices with the Hilbert–Schmidt inner product, P is an orthogonal projection.
Write Q = 1−P, s = √(1−‖ρ‖²), t = √(1−‖σ‖²), a = ‖Qρ‖, b = ‖Qσ‖. Since ‖Pρ‖² = ‖ρ‖² − a²,

F\_N(Pρ,Pσ) − F\_N(ρ,σ) = −⟨Qρ,Qσ⟩ + √(s²+a²) √(t²+b²) − st ≥ −ab + (st + ab) − st = 0,

by Cauchy–Schwarz twice (in R² and in matrix space). F\_C follows from F\_N.

### 3. F\_A is concave in each argument
Fix σ and put g(ρ) = tr(√ρ √σ) on the cone of positive semidefinite matrices. g ≥ 0, and g is
concave (x ↦ x^{1/2} is operator concave, and X ↦ tr(X√σ) is positive and linear). g is
positively homogeneous of degree 1/2, so f = g² = F\_A(·,σ) is homogeneous of degree 1.

Take ρ1, ρ2 and p ∈ (0,1), with f\_i = f(ρ\_i).
- If f1, f2 > 0: put T = p f1 + (1−p) f2, λ = p f1/T, x\_i = ρ\_i/f\_i (so g(x\_i) = 1). Then
  pρ1 + (1−p)ρ2 = T(λx1 + (1−λ)x2), and g(λx1 + (1−λ)x2) ≥ 1, so f(pρ1 + (1−p)ρ2) ≥ T.
- If f1 = 0: operator monotonicity of √ gives g(pρ1 + (1−p)ρ2) ≥ g((1−p)ρ2) = √(1−p) g(ρ2), so
  f(mix) ≥ (1−p) f2.

(The same argument, with g = tr|√ρ√σ|, gives the known separate concavity of the Uhlmann fidelity.)

### 4. F\_C is a squared cosine of a half-angle
Let m = 1 − 1/d, and map each state to the unit vector
u(ρ) = (ρ − I/d, √(1 − trρ²)) / √m in (Hermitian matrices) ⊕ R.
It is a unit vector because ‖ρ − I/d‖² = trρ² − 1/d. Then
m⟨u(ρ),u(σ)⟩ = tr(ρσ) − 1/d + √(1−trρ²)√(1−trσ²) = F\_N − 1/d.
With 1−α = d/(2(d−1)), (1−α)m = 1/2 and α + (1−α)/d = 1/2, so

**F\_C(ρ,σ) = (1 + cos φ)/2 = cos²(φ/2)**, where φ ∈ [0,π] is the angle between u(ρ) and u(σ).

The angle between unit vectors is a metric (spherical distance), so arccos√F\_C = φ/2 is a metric.
√(1−√F\_C) = √2 sin(φ/4), and h(t) = sin(t/4) is increasing and concave on [0,π], so it is
subadditive. Then h∘φ is again a metric. (√(1−F\_C) = sin(φ/2) is a metric for the same reason;
the paper already ticks it.) For d = 2 this is the Bloch-ball picture of the Bures angle, since
F\_C = F\_1 for qubits.

### 5. F\_A
√F\_A = ⟨√ρ, √σ⟩ with ‖√ρ‖ = ‖√σ‖ = 1, so arccos√F\_A is the angle between unit vectors, a metric.

### 6. F\_AM (already known)
√(1 − F\_AM) = ‖ρ−σ‖ / √(‖ρ‖² + ‖σ‖²) = ρ\_{2,1}(ρ,σ)/√2 in the notation of P. Hästö, "A new
weighted metric: the relative metric I", J. Math. Anal. Appl. 274 (2002), arXiv:math/0108025,
Theorem 1.1. That theorem says ρ\_{p,1} is a metric on R^n for all p ≥ 1, and any three points of a
real inner product space lie in a copy of R^3. The same theorem also settles B. Galvan's 2014
conjecture (arXiv:1401.1524) that ‖x−y‖/(‖x‖^p+‖y‖^p)^{1/p} is a distance on every inner product space.

## What Lean checks

[`lean/FidelityReviewOpenEntries.lean`](lean/FidelityReviewOpenEntries.lean) (844 lines, one file, Lean 4.36 with Mathlib; no `sorry`; every
main theorem depends only on the standard axioms propext, Classical.choice, Quot.sound). Everything
is stated for complex n×n matrices, with density matrices given as `IsDensity ρ := ρ.PosSemidef ∧ tr ρ = 1`.
The definitions are the paper's: `FN`, `FC` (with r = 1/(d−1), d = card n ≥ 2), and
`FA ρ σ = (Re tr(√ρ√σ))²` with the matrix square root `CFC.sqrt`.

| Lean theorem | Statement |
|---|---|
| `FR.FN_pinch` | F\_N(ρ,σ) ≤ F\_N(Pρ,Pσ) for every pinching P = Σ Π\_i·Π\_i (orthogonal projections), Hermitian ρ, σ with tr ρ² ≤ 1 |
| `FR.FC_pinch` | the same for F\_C, density matrices |
| `FR.FN_jointly_concave` | F\_N is jointly concave (the review's ref. [20] result, reproved here) |
| `FR.FC_jointly_concave`, `FR.FC_concave_left` | F\_C is jointly and separately concave on density matrices |
| `FR.FC_eq` | F\_C(ρ,σ) = (1 + cos φ)/2, where φ is the angle between u(ρ) and u(σ) |
| `FR.DC_metric` | arccos√F\_C is a metric on density matrices (nonnegative, symmetric, zero iff equal, triangle) |
| `FR.DC2_metric` | √(1−√F\_C) is a metric on density matrices |
| `FR.FA_concave_left`, `FR.FA_concave_right` | F\_A is concave in each argument, on all PSD matrices |
| `FR.DA_metric` | arccos√F\_A is a metric on density matrices |

Supporting lemmas proved in the file include tr ρ² ≤ 1 for density matrices (via the spectral theorem),
Cauchy–Schwarz for Re tr(XY), and the operator inequality a√X + b√Y ≤ √(X+Y) for a² + b² = 1. That
inequality comes from X + Y − (a√X + b√Y)² = (b√X − a√Y)² and operator monotonicity of √.
Not in Lean: the F\_AM entry (credited to Hästö, outside the headline).

check.py (random tests of all statements, d = 2..5) and identity\_check.py (F\_C = (1+⟨u,u'⟩)/2,
error below 1e-15) agree.

## Earlier claims

We found no earlier resolution of these entries (searched 29 December 2026: GitHub issues, READMEs and code for the arXiv id, the title and the fidelity names; indexes of AI-written preprints and results; arXiv; and the citing works known to OpenAlex whose titles mention fidelity, metrics, distances, concavity or monotonicity, read where they are on arXiv). Related earlier work, which we credit:

- J. A. Miszczak, Z. Puchała, P. Horodecki, A. Uhlmann and K. Życzkowski, "Sub- and super-fidelity as bounds for quantum fidelity", Quantum Inf. Comput. 9 (2009), arXiv:0805.2037, Sec. 7.3, embed density matrices as unit vectors (H, √(1−trH²)) and prove that √(1−F\_N) and arccos F\_N are metrics. They leave open whether arccos √F\_N is one. Our proof for F\_C uses the same kind of embedding, centred at I/d.
- Z. Ma, F.-L. Zhang and J.-L. Chen, Phys. Rev. A 78, 064305 (2008), arXiv:0809.1786, checked the metric properties of distances built from the A-fidelity numerically and left an analytic proof for later.
- The joint concavity of F\_C follows at once from that of F\_N (Mendonça et al., the review's ref. [20]), as shown above.
- The 2023 paper "Metrics induced by certain Hilbert–Schmidt fidelities on positive semi-definite matrices" (Infin. Dimens. Anal. Quantum Probab. Relat. Top., doi 10.1142/S0219025723500078) treats the angles for geometric, harmonic, min and max means, not F\_C or F\_A.
- Not read: Y. Guo, L. Zhang and H. Yuan, "Entanglement measures induced by fidelity-based distances", Quantum Inf. Process. 19 (2020), which cites the review and is not open access.
