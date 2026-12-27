# Alabdulmohsin's real-root conjecture for the polynomials F_r(x) is false (first failure at r = 18)

**AI-assisted proof (Claude)**

## Source

I. M. Alabdulmohsin, *A generalization of classical formulas in numerical integration and series convergence acceleration*, arXiv 2106.07621 (June 2021), Section 3.2. The polynomials F_r(x) are defined by the exponential generating function (paper, eq. before Table 2.1)

    z / ((1+xz)^{1/x} - 1) = sum_{r>=0} F_r(x) z^r / r!.

F_r has degree r, F_r(0) = B_r (Bernoulli numbers), F_r(1) = 0 for r >= 1 and F_r(-1) = 0 for r >= 2 (shown in the paper). These are Carlitz's degenerate Bernoulli numbers beta_r(lambda), viewed as polynomials in lambda = x.

The paper then states: *"We conjecture that all of the remaining roots of F_r(x) are real and lie in [-1, +1] for r >= 2."*

## Result

The conjecture holds for 2 <= r <= 17 and **fails for every r from 18 to 40** (the range checked). F_18 has exactly 14 real roots (all in [-1,1]) and 4 non-real roots, approximately

    x = ±0.346432 ± 0.015280 i.

Exactly,

    F_18(x) = -30342376302478019/1596 x^18 + 31384184832000 x^16 - 15448836725568 x^14
              + 24183004616712/7 x^12 - 403089260847 x^10 + 50714502969/2 x^8
              - 5807141197/7 x^6 + 12591033 x^4 - 271275/4 x^2 + 43867/798.

(Its constant term is B_18 = 43867/798, as it must be.)

## Certificate

`verify.py` computes F_r with exact rational arithmetic straight from the generating function (series of log(1+xz)/x, exponential, reciprocal), checks F_1..F_5 against the paper's Table 2.1 and F_r(0) = B_r, and counts real roots of F_r exactly with Sturm sequences (sympy `count_roots`, exact rational input). F_18 is squarefree (gcd(F, F') = 1), so "14 distinct real roots out of degree 18" means 4 roots are non-real. The non-real roots are also seen with 60-digit mpmath root finding.

Number of non-real roots of F_r (exact):

| r | 2–17 | 18–26 | 27–33 | 34–40 |
|---|---|---|---|---|
| non-real roots | 0 | 4 | 8 | 12 |

So the conjecture is false in a growing way, not by a single exception. All real roots that do occur lie in [-1,1] for r <= 40 (that weaker half was not proved here).

## What stays open

- Whether all *real* roots of F_r lie in [-1,1] for every r (true for r <= 40).
- The asymptotic distribution of the zeros (the non-real ones appear near ±0.29 to ±0.35 and come in groups of four by the symmetry F_r(-x) = (-1)^r F_r(x) plus conjugation).

## Prior claims checked

GitHub PR/issue search for "2106.07621" (0 hits), Zenodo search, web search for the conjecture and for zeros of degenerate Bernoulli numbers in lambda: nothing found that addresses it. The arXiv page lists no journal version.

## Lean check

`DegenerateBernoulli.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound).

* **Checked:** starting from the generating function, F_18 is the polynomial given above (`F18`), it has a non-real root (`nonreal_root`), and so the conjecture is false (`conjecture_false`). The non-real root comes from Laguerre's inequality F·F″ ≤ (F′)², which every real-rooted polynomial satisfies and which F_18 violates at x = 7/20. That polynomials with this generating function exist is also proved (`exists_F`).
* **Assumed:** nothing.
* **By script only:** the exact number of real roots, the cases r = 2 to 17, and r = 19 to 40.
