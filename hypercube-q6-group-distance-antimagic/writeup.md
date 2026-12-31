# Which hypercubes are ℤ₂^d-distance antimagic: the missing case Q₆

**AI-assisted proof (Claude)**

## The question

S. Cichacz, D. Froncek, K. Sugeng, S. Zhou, *Group distance magic and antimagic graphs*, arXiv:1309.7454 (Acta Math. Sin. Engl. Ser. 32 (2016)).

A graph G is **Γ-distance antimagic** (Γ an abelian group with |Γ| = |V(G)|) if there is a bijection ℓ : V(G) → Γ such that the weights w(x) = Σ\_{y ∼ x} ℓ(y) are pairwise distinct.

The paper proves (Theorem 3.9) that the hypercube Q\_d is ℤ₂^d-distance antimagic when d ≥ 3 is odd or d ≡ 0 (mod 4). Remark 3.10 says: "at the time of writing we do not know whether Q₆ is ℤ₂⁶-distance antimagic", and that a yes for Q₆ settles every d ≡ 2 (mod 4), d ≥ 6. The final list asks (Problem 3): "Prove or disprove that Q₆ is ℤ₂⁶-distance antimagic."

The later paper by Anholcer, Cichacz, Froncek, Simanjuntak and Qiu, *Group distance magic and antimagic hypercubes* (Discrete Math. 344 (2021) 112625), still quotes the result as "if n is odd or n ≡ 0 (mod 4)" (its Theorem 1.7). Its own antimagic result covers odd n.

## Result

Credit: the paper proves odd d and d ≡ 0 (mod 4), and gives the reduction to Q₆ (Remark 3.10). What is new here is Q₆, and with it the complete classification.

**Theorem.** Q₆ is ℤ₂⁶-distance antimagic. Hence, for every d ≥ 1, Q\_d is ℤ₂^d-distance antimagic if and only if d ≠ 2.

The missing case was Q₆. The other parts are the paper's, re-proved in Lean:
- **d odd** (paper, Theorem 3.9): ℓ = identity. Then w(x) = d·x + Σᵢeᵢ = x + const, which is injective.
- **d = 2**: Q₂ = C₄, and opposite vertices have the same neighbours, so w(0) = w(e₀+e₁).
- **d even, d ≥ 4**: start from Q₄ (the paper's case) and Q₆ (new) and go up in steps of 4 using Q\_{m+n} = Q\_m □ Q\_n (the paper's Remark 3.10 and Corollary 3.6(a)). For m, n even, take ℓ(x, y) = (ℓ₁(x), ℓ₂(y)). The weight is (w₁(x) + n·ℓ₁(x), w₂(y) + m·ℓ₂(y)) = (w₁(x), w₂(y)), because the extra terms vanish in characteristic 2.

## The labelling

Write a vertex of Q₆ as an integer x in 0..63 (its 6 bits are the coordinates). Write a group element of ℤ₂⁶ the same way, so the group operation is bitwise xor. Then ℓ(x) is entry x of

```
49 40 37 57 13  2 30 60  1 54 56 39 28 29 34 58
 4  6 42 15 35  0 59 33 21 53 44 55 17 62 46 47
10 43 24 50  7 18 26 22 11 38  3 63 20 27 61 41
19 31  5 51 16  9 45  8 14 32 36 48 23 12 52 25
```

and w(x) = ℓ(x⊕1) ⊕ ℓ(x⊕2) ⊕ ℓ(x⊕4) ⊕ ℓ(x⊕8) ⊕ ℓ(x⊕16) ⊕ ℓ(x⊕32). The labels and the 64 weights are both permutations of 0..63.

**Why it needed a search.** A linear labelling fails here: if ℓ is affine, then w(x) = Σᵢ ℓ(x + eᵢ) = 6ℓ(x) + const = const, because 6 is even. That is why the paper's linear-algebra methods leave out d ≡ 2 (mod 4). The labelling above is far from affine. It was found in a few seconds by simulated annealing on label swaps ([scripts/search.c](scripts/search.c)). The objective was the number of distinct weights.

## What is checked

- **Lean 4 + Mathlib** ([lean/HypercubeAM.lean](lean/HypercubeAM.lean), Lean 4.36.0 with Mathlib v4.36.0, standard axioms only). Q\_d is defined as a `SimpleGraph` on `Fin d → ZMod 2`: two words are adjacent when they differ in exactly one coordinate. `DistanceAntimagic d` means there is a bijection ℓ whose sums over neighbour sets are injective. Headline: `HypercubeAM.classification : DistanceAntimagic d ↔ d ≠ 2`, for every d. Also `HypercubeAM.q6_distance_antimagic`. The labellings of Q₄ and Q₆ are checked by kernel `decide`. The odd case, the d = 2 case, the product step and the induction are general proofs.
- **Python** ([scripts/check.py](scripts/check.py)): an independent recheck of the Q₆ labelling.

## Earlier claims

Searched: OpenAlex (all 10 citers of the journal version by title; the 2021 hypercube paper's abstract and text via ScienceDirect; the 2024 zero-sum partitions paper, arXiv:2203.09395; Batal arXiv:2609.05934), GitHub issue, code and README searches ("distance antimagic", the arXiv id), indexes of AI-written preprints and results, DataCite (Zenodo), and web searches. No earlier answer to the Q₆ question was found. Not read: Gallian's dynamic survey, and the parts of the 2021 paper that the ScienceDirect page did not show.
