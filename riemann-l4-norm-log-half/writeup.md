# The L⁴ norm of Σ n^{-1/2} e^{2πin²x} is of order (log N)^{1/2}: a conjecture of Eceizabarrena and Vilaça da Rocha is false

**AI-assisted proof (Claude)**

## Source

D. Eceizabarrena and V. Vilaça da Rocha, *An analytical study of flatness and intermittency through Riemann's non-differentiable functions*, arXiv:2103.12540 (v2, Feb 2022, accepted manuscript; SIAM J. Math. Anal.).

Their Theorem 4.4 (case s = 1/4, p = 4) gives

  (log N)^{1/2} ≲ ‖ Σ_{n=1}^{N} e^{2πin²x} / n^{1/2} ‖_{L⁴(0,1)} ≲ (log N)^{3/4},

and right after it they state

> **Conjecture 4.5.** It seems reasonable to conjecture that ‖ Σ_{n=1}^{N} e^{2πin²x}/n^{1/2} ‖_4 ≃ (log N)^{3/4}.

## Result

**Theorem.** Let f_N(x) = Σ_{n=1}^{N} n^{-1/2} e^{2πin²x}. There is an absolute constant K with ‖f_N‖_4^4 ≤ K (log N)² for N ≥ 2. Hence

  ‖f_N‖_4 ≃ (log N)^{1/2},

so the lower bound in Theorem 4.4 is the true order and Conjecture 4.5 is false.

(The upper bound (log N)^{3/4} also follows from the recent Λ(4)-type inequality ‖f‖_4 ≤ 100 (log N)^{1/4} ‖f‖_2 for polynomials with square frequencies, arXiv:2612.14403, Theorem 1.1. That bound is sharp over all coefficient sequences, but not for these coefficients.)

## Proof

By Parseval,

  T(N) := ‖f_N‖_4^4 = Σ (abcd)^{-1/2},

summed over (a,b,c,d) ∈ [1,N]⁴ with a² + b² = c² + d². The lower bound T(N) ≥ (Σ_{n≤N} 1/n)² comes from the solutions (c,d) = (a,b). We prove the upper bound.

**Trivial solutions.** If {c,d} = {a,b} as multisets, the weight is 1/(ab). These solutions contribute at most 2(Σ_{n≤N} 1/n)² ≤ 2(1 + log N)².

**Normalising.** The symmetries a↔b, c↔d and (a,b)↔(c,d) generate a group of order 8. It preserves the equation, the weights and nontriviality. Every nontrivial solution has an image with b = max(a,b,c,d) and d ≥ c, so the nontrivial part is at most 8 Σ' w, where Σ' runs over nontrivial solutions with b ≥ d ≥ c and b ≥ a.

For such a solution, a ≠ c, since a = c forces b = d. Then b² − d² = c² − a² ≥ 0 gives a < c ≤ d < b. Also 2d² ≥ c² + d² = a² + b² > b², so d > b/√2. Put v = b + d and u = b − d ≥ 1. Then uv = c² − a², so v divides c² − a², and (a,c,v) determines (b,d).

**Dyadic boxes.** Let A, C, B be powers of 2 with a ∈ [A,2A), c ∈ [C,2C) and b ∈ [B,2B). Then A ≤ C ≤ B and v ∈ (B, 4B). The weight is

  w = (abcd)^{-1/2} ≤ 2^{1/4} / (B √(AC)).

Let M(A,C,B) be the number of triples (a,c,v) with a ∈ [A,2A), c ∈ [C,2C), a < c, v ∈ (B,4B) and v | c² − a². For each such triple, write x = c − a, y = c + a, v₁ = gcd(v,x) and v₂ = v/v₁. Then v₁ | x, and v₂ | y because v | xy.

*Bound (i).* We have 1 ≤ x < 2C and 2 ≤ y < 4C. Also v ≤ xy < 8C², so M = 0 unless 8C² > B. The triple is determined by (x, y, v₁, v₂). So M ≤ Σ (2C/v₁)(4C/v₂), summed over pairs with v₁ < 2C, v₂ < 4C and B < v₁v₂ < 4B. Each term is at most 8C²/B. For fixed v₁, the number of v₂ is at most 3B/v₁ + 1, and it is zero unless v₁ > B/(4C). Hence

  #pairs ≤ 3B(1 + log(8C²/B)) + 2C,

and since C ≤ B,

  M ≤ C² (40 + 24 log(8C²/B)) ≤ 112 C² ℒ,  where ℒ = 1 + log 4B.

*Bound (ii).* Fix a and a pair (v₁,v₂) with B < v₁v₂ < 4B. The c ∈ [C,2C) with c ≡ a (mod v₁) and c ≡ −a (mod v₂) exist only if g = gcd(v₁,v₂) divides 2a. Then they form one residue class mod v₁v₂/g, so there are at most Cg/(v₁v₂) + 1 of them. Summing:

- The "+1" terms give at most Σ_{n<4B} τ(n) ≤ 4Bℒ.
- The main terms give C Σ_{g|2a} (1/g) Σ_{B/g² < n < 4B/g²} τ(n)/n ≤ 4Cℒ σ_{−1}(2a).

Now σ_{−1}(2a) ≤ (3/2) σ_{−1}(a) and Σ_{a<2A} σ_{−1}(a) ≤ 2A ζ(2). So, using C ≤ B,

  M ≤ 4ABℒ + 20ACℒ ≤ 24 AB ℒ.

**Summing the boxes.** The box (A,C,B) contributes at most

  2^{1/4} M / (B√(AC)) ≤ 2^{1/4} · 112 ℒ · min( C^{3/2}/(B√A), √(A/C) ).

Write C = B·2^{−s} and A = C·2^{−t} with s, t ≥ 0. The minimum is min(2^{−s+t/2}, 2^{−t/2}). Its sum over t ≥ 0 is at most 7·2^{−s/2}, and the sum of that over s ≥ 0 is at most 24. So each B contributes at most 2^{1/4}·112·24·ℒ. There are at most 1 + log₂N values of B, so

  T(N) ≤ 2(1 + log N)² + 8·2^{1/4}·2688·(1 + log₂N)(1 + log 8N) = O((log N)²). ∎

**Where the (log N)² comes from.** The trivial solutions and the balanced boxes A ≍ C ≍ B each give about log B per scale B. Unbalanced boxes decay geometrically, so nothing produces a third logarithm.

## Checks (verify.py, output in verify_output.txt)

- T(N) computed exactly from the definition, as Σ_m S(m)² with S(m) = Σ_{a²+b²=m} (ab)^{−1/2}, for N = 100, 300, 1000, 3000, 8000:
  - T/(log N)² goes 3.37, 3.53, 3.68, 3.80, 3.89 (slowly levelling off, as a c·log² + c′·log shape would).
  - T/(log N)³ falls: 0.73, 0.62, 0.53, 0.47, 0.43.
- Brute-force counts of M(A,C,B) for all dyadic boxes with B ≤ 256 satisfy both bounds (i) and (ii).

## What stays open

- The same paper leaves gaps at the other endpoint: 1/4 < s < 1/2 with p = 2/(1 − 2s), where (log N)^{1/p} ≲ ‖·‖_p ≲ (log N)^{1/2}. That case is not treated here.
- The constant in ‖f_N‖_4^4 ~ c (log N)² is not determined. The numerics suggest c is roughly 4 to 5.

## Prior-art check (2026-12-26)

- No GitHub pull request mentions 2103.12540.
- No Zenodo record found.
- Web search found only arXiv:2612.14403 (Dec 2026), which cites the paper only for s < 1/4 and gives the (log N)^{3/4} upper bound in general, and arXiv:2612.14190 (Λ(4) constant of the squares, which does not treat these coefficients).
- The authors' later paper arXiv:2412.04926 does not revisit the question.

## Lean check

`RiemannL4.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound).

* **Checked:** (log N)^(1/2) ≤ ‖f_N‖_4 ≤ 8 (log N)^(1/2) for every N ≥ 2 (`order`), and that no lower bound k (log N)^(3/4) with k > 0 holds for all N, so Conjecture 4.5 is false (`conjecture_false`). Parseval is included (`parseval`).
* **Assumed:** nothing.

The Lean proof of the upper bound is shorter than the one above, with no dyadic boxes and no divisor sums. For a normalised nontrivial solution (a < c ≤ d < b) put α = gcd(c−a, b−d) and write c−a = αβ, b−d = αγ, b+d = βδ, c+a = γδ. Then γ ≤ β, and since d > b/√2 the weight is at most 5/(βδ) · ((γδ−αβ)γδ)^(−1/2). For fixed β and δ, the sum of ((γδ−αβ)γδ)^(−1/2) over 1 ≤ γ ≤ β and α ≥ 1 with αβ < γδ is at most 5: for each γ the values γδ−αβ form a progression with step β, and as γ runs over 1, …, β the smallest terms, the residues of γδ mod β, are evenly spread (`inner_sum`). So the nontrivial solutions contribute at most 8 · 25 · (Σ_(n≤2N) 1/n)².
