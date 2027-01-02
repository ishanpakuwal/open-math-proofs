# (JLL) and (TAAMP) do not imply Holtz's condition: a counterexample to a conjecture in "The NIEP"

**AI-assisted proof (Claude)**

## Source

C. R. Johnson, C. Marijuán, P. Paparella, M. Pisonero, "The NIEP", in *Operator Theory, Operator Algebras, and Matrix Theory* (Birkhäuser, 2018), doi 10.1007/978-3-319-72449-2\_10; Section on necessary conditions. We quote arXiv:1703.10992; v1 and v2 have identical wording. We could not open a copy of the published chapter. They state:

> **Conjecture.** (JLL) and (TAAMP) imply all known necessary conditions. (It is enough to prove that (JLL) and (TAAMP) imply (H)).

The conditions, for a list Λ = (λ₁, …, λ\_n) with Perron element ρ = max |λ\_i| ∈ Λ, power sums s\_k, and characteristic polynomial x^n + k₁x^{n−1} + k₂x^{n−2} + k₃x^{n−3} + ⋯:

- **(JLL)** (Johnson; Loewy–London): s\_k^m ≤ n^{m−1} s\_{km} for all k, m ≥ 1.
- **(TAAMP)** (Torre-Mayo, Abril-Raymundo, Alarcia-Estévez, Marijuán, Pisonero, LAA 2007):
  - k₁ ≤ 0;
  - k₂ ≤ (n−1)/(2n)·k₁²;
  - k₃ is bounded by the explicit piecewise expression in k₁, k₂ quoted in the survey.
- **(H)** (Holtz, PAMS 2005): the Newton inequalities c\_k² ≥ c\_{k−1}c\_{k+1} (k = 1, …, n−1) for c\_k = E\_k(ρ − Λ)/C(n,k). They are necessary because ρI − A is an M-matrix.

## Result

Let z = 7/10 + (9/20)i, w = −3/10 + (3/5)i, and Λ = (1, z, z̄, w, w̄). Then:

**Perron element.** |z|² = 0.6925 and |w|² = 0.45, so ρ = 1.

**Characteristic polynomial.** x⁵ − (9/5)x⁴ + (441/400)x³ − (517/1000)x² + (4209/8000)x − 2493/8000.

**(TAAMP) holds.**
- k₁ = −9/5 ≤ 0.
- k₂ = 441/400 = 1.1025 ≤ (2/5)k₁² = 1.296.
- The k₃ bound is in its first case and is ≥ −0.258 > k₃ = −0.517.

**(JLL) holds for all k, m ≥ 1.**
- s\_k = 1 + 2 Re z^k + 2 Re w^k.
- The pairs with km < 20 are checked in exact rational arithmetic.
- For km ≥ 20: s\_{km} ≥ 9/10 by |z| ≤ 5/6 and |w| ≤ 17/25, and s\_k ≤ 1 + 2(5/6)^k + 2(17/25)^k.
- Seven cases in k then give s\_k^m ≤ (9/10)·5^{m−1}.
- The tightest pair is k = 1, m = 5: 1.8⁵ ≈ 18.9 ≤ 5⁴·s₅ ≈ 21.7.

**(H) fails at k = 3.** For μ = 1 − Λ:
- E₂ = 1561/400, E₃ = 3981/2000, E₄ = 4797/8000;
- c₃² − c₂c₄ = −5743863/800000000 < 0.

**Every power sum is positive.** s\_k > 0 for all k ≥ 1; the smallest is s₅ ≈ 0.0348. So every trace-type condition in the survey holds: the trace condition, the k-th moment condition and JLL. Only the M-matrix (Newton) condition fails.

**Why Λ is not realizable.** Suppose A ≥ 0 had spectrum Λ. Then ρ(A) = 1, and I − A would be an M-matrix with spectrum 1 − Λ. Holtz proved that M-matrices satisfy the Newton inequalities, which 1 − Λ violates.

So Λ satisfies (JLL) and (TAAMP) but not (H), and the conjecture is false.

**Remarks.**
- Holtz's own example showing that (JLL) does not imply (H) is (a, a, a, 0, b, b̄) with a ≈ 3.6702, b ≈ 2.5054 + 2.0229i. It fails (TAAMP), because its k₃ ≈ −366.1 exceeds the bound ≈ −369.4. So the survey's conjecture was not already refuted by it.
- A random search (`code/s.py`) finds violations for n = 5 and 6 but none for n = 4.

## Lean

`lean/JLLTaampHoltz.lean`: Mathlib, about 5 s. Axioms: propext, Classical.choice and Quot.sound.
- `JLLH.conjecture_false`: 1 ∈ Λ and every element has modulus ≤ 1, |Λ| = 5, s\_k > 0 for every k, `JLL Λ 5`, `TAAMP Λ 5` and `¬ HoltzH Λ 1 5`.
- The definitions transcribe the survey's formulas.
- JLL is proved for all k, m: exact finite check by `decide +kernel`, plus the analytic tail.

## Earlier claims

No settlement of this conjecture was found. Searches covered:
- the 41 OpenAlex citers of the book chapter (titles; the Zenodo NIEP papers among them, by abstract);
- GitHub code, issue and README searches for "TAAMP", the arXiv id and the topic;
- Z. He's catalogue;
- a web search.

Also searched:
- GitHub README searches for each author's surname and for the topic. One hit was the Thrinador/nonsensicallynonnegative NIEP wiki; its pages were read and it lists JLL and Holtz but says nothing on this conjecture.
- The KAVentures/conjectures catalogue (no NIEP entry).

Unread:
- The PDF of Fathi's Zenodo 23625150. Its record description (read) does not mention JLL, TAAMP, Holtz or Newton inequalities, and we could not download the PDF.
- Teklu's Zenodo 25078591, abstract only (∃ℝ-completeness of the NIEP).
- The bodies of the citing papers.
