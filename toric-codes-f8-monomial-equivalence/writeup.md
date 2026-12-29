# Three open cases of toric surface codes over F₈ are monomially equivalent

**AI-assisted proof (Claude)**

**Lean status:** complete.

## The question

A toric surface code C\_P(F\_q) evaluates the monomials x^a y^b, (a, b) a lattice point of a polygon P, at all points of the torus (F\_q^\*)². Lattice-equivalent polygons give monomially equivalent codes (Little and Schwarz), so the classification of toric surface codes of dimension k starts from the lattice-equivalence classes of polygons with k lattice points, and then asks which of these give monomially equivalent codes over each small field.

* Luo, Yau, Zhang and Zuo, *On classification of toric surface codes of low dimension*, Finite Fields Appl. 33 (2015), [arXiv:1402.0060](https://arxiv.org/abs/1402.0060), classify dimension 6. Their Theorem 1.2 leaves one case open: "the monomial equivalence of C\_{P6^(4)} and C\_{P6^(5)} over F\_8 remains open." Since the two codes have the same weight enumerator, they state **Conjecture 1.1**: these two codes over F\_8 are monomially equivalent.
* Classifying dimension 7, *Classifying toric surface codes of dimension 7*, Involve 14 (2021), [arXiv:2009.09821](https://arxiv.org/abs/2009.09821), Theorem 1.2, leaves two cases open, (d) P7^(4) and P7^(7) over F\_8 and (e) P7^(6) and P7^(5) over F\_8. Their Remark 3.5 repeats that the dimension-6 case over F\_8 also remains open, and says that attempts to extend a computer check to F\_8 were unsuccessful.
* Hussain, Luo, Yau, Zhang and Zuo, *On classification of toric surface codes of dimension seven*, Comm. Anal. Geom. 28 (2020) 263–319, state **Conjecture 1.1**: C\_{P7^(4)} ~ C\_{P7^(7)} and C\_{P7^(5)} ~ C\_{P7^(6)} over F\_8 (and a third pair, P7^(10) and P7^(19) over F\_29). Their Theorem 1.2 lists all three pairs as open. The 2021 paper later showed the third pair inequivalent (different minimum distances), so part (3) is false.

## Result

All three pairs are monomially equivalent over F\_8. So Conjecture 1.1 of Luo–Yau–Zhang–Zuo holds, and so do parts (1) and (2) of Conjecture 1.1 of Hussain–Luo–Yau–Zhang–Zuo. Part (3) of the latter (over F\_29) was already refuted in the 2021 paper.

## Proof

On the torus every coordinate satisfies x^{q−1} = 1, so a monomial depends only on its exponent modulo q − 1. Let A be an integer 2×2 matrix that is invertible modulo q − 1 and let s ∈ ℤ². The map σ(x, y) = (x^{a₁₁} y^{a₂₁}, x^{a₁₂} y^{a₂₂}) is a bijection of the torus, and

  (x^{s₁} y^{s₂}) · m\_p(σ(x, y)) = m\_{Ap+s}(x, y),

where m\_p denotes the monomial with exponent p. So if Q ≡ A·P + s (mod q − 1) as sets of residues, then the generators of C\_Q are those of C\_P after permuting coordinates by σ and multiplying coordinate (x, y) by the nonzero scalar x^{s₁} y^{s₂}. Hence C\_P and C\_Q are monomially equivalent. Lattice equivalence is the special case where A is unimodular over ℤ; working modulo q − 1 allows more maps.

Over F\_8 (q − 1 = 7) the three pairs are related this way. With the polygons as drawn in the two papers:

| Pair | Lattice points of the first polygon | Lattice points of the second polygon | Map p ↦ Ap + s (mod 7) |
|---|---|---|---|
| P6^(4), P6^(5) | (0,−1), (0,0), (1,0), (2,0), (3,0), (0,1) | (−1,−1), (0,0), (1,0), (2,0), (3,0), (0,1) | (p₁, p₂) ↦ (−p₁ + 3p₂ + 3, −p₂) |
| P7^(4), P7^(7) | (0,1), (0,0), (1,0), (2,0), (3,0), (4,0), (−1,−1) | (−1,1), (−1,0), (0,0), (1,0), (2,0), (3,0), (1,−1) | (p₁, p₂) ↦ (−p₁ + 3p₂ + 3, p₂) |
| P7^(6), P7^(5) | (−1,1), (−1,0), (0,0), (1,0), (2,0), (3,0), (0,−1) | (−1,1), (−1,0), (−1,−1), (0,0), (1,0), (2,0), (3,0) | (p₁, p₂) ↦ (−p₁ + 3p₂ + 2, p₂) |

For example, in the first row (0,−1) goes to (0,1), (0,0) to (3,0), (1,0) to (2,0), (2,0) to (1,0), (3,0) to (0,0), and (0,1) goes to (6,6) ≡ (−1,−1).

P6^(4) and P6^(5) come from the paper's Table 3.1 (P5^(2) = conv{(0,0),(3,0),(0,1)} with (0,−1) or (−1,−1) added). The dimension-7 polygons were read off Figure 1 of the 2021 paper. As a check of the reading, both papers report that each pair has equal weight enumerators over F\_8, and `weight_enumerators.py` confirms this for our coordinates. The same mechanism also explains the F\_7 equivalence of P6^(5) and P6^(6) that Luo et al. proved with Magma (an affine map modulo 6 relates them; see `affine_search.py`).

## Lean

[`lean/ToricF8.lean`](lean/ToricF8.lean) (165 lines, Lean 4 with Mathlib, a few seconds, axioms propext, Classical.choice, Quot.sound only):

* `monoEquiv_of_affine`: for any finite field K, if the exponent sets P and Q correspond under p ↦ Ap + s modulo |K^×| with A invertible modulo |K^×|, then the toric codes (the spans of the monomial evaluation vectors on K^× × K^×) are monomially equivalent: a permutation of the torus and nonzero scalars carry one onto the other.
* `conjecture_1_1`, `case_d`, `case_e`: the three pairs, for every field K with 8 elements.
* `exists_field_8`: such a field exists (GaloisField 2 3), so the statements are not vacuous.

The paper's codes use translates of the polygons inside the box [0, q − 2]²; translations are the case A = I of the same theorem, so this changes nothing.

## Earlier claims

None found (searched 29 December 2026). Both papers list the cases as open, the 2021 paper repeating the dimension-6 case. We searched GitHub issues, code and READMEs, indexes of AI-written preprints and results, DataCite, OpenAlex title search, and the papers citing both classifications (Brown–Kasprzyk 2012, Soprunov–Soprunova 2015 survey arXiv:1411.0028, projective toric codes arXiv:2003.10357, toric 3-fold codes arXiv:2103.16763, terraced polytopes 2022). The idea that exponents matter only modulo q − 1 is elementary and is used, for example, in Ruano's work on generalized toric codes (as cited in arXiv:1411.0028). What is new here is applying it to these three pairs. The labels P7^(4), …, P7^(7) mean the same polygons in the 2020 and 2021 papers: our weight enumerators for the two dimension-7 pairs begin 1 + 245x^21 + 1225x^28 + 6762x^35 + … and 1 + 245x^21 + 1225x^28 + 7791x^35 + 3773x^36 + 16464x^37 + 34986x^38 + …, matching Table A.1 of the 2020 paper term by term.
