# A field problem behind Kendall τ permutation codes: all powers of 2 work; the only odd sizes that work are 3, 5 and 9

**AI-assisted proof (Claude)**

## The question

X. Wang, Y. Zhang, Y. Yang and G. Ge, *New bounds of permutation codes under Hamming metric and Kendall's τ-metric*, Des. Codes Cryptogr. 85 (2017), arXiv:1611.07188, Section 4 (page 9 of the arXiv version), want to sharpen their lower bound on A_K(n,5) by choosing the Bose–Chowla integers d_i (defined by y^{d_i} = y + α_i, y a primitive element of F_{q²}, α_i running over F_q) so that no sum of three of them is 0 modulo q² − 1. They state:

> **Problem.** For any prime power pⁿ, find a, b ∈ F_{pⁿ} such that y² = ay + b is an irreducible polynomial in F_{pⁿ}, and the system
> a² + b + ai + aj + ak + ij + ik + jk = 0, ab + ib + jb + kb + ijk = 1,
> with i, j, k being indeterminate, has no solution in F³_{pⁿ}.
>
> Via computer search, although the desired a and b do not exist for F₅ and F₇, yet they do exist for primes 11, 13, 17, 19, 23. We conjecture that it may be true that there are infinitely many prime powers for which the desired a and b exist.

The system says exactly (y+i)(y+j)(y+k) = 1 in F_{q²} (expand with y² = ay + b, y³ = (a²+b)y + ab). Write q = pⁿ and call (a, b) **good** if no (i, j, k) solves it, and **good for distinct triples** if no solution has i, j, k pairwise distinct. The coding application only needs the second notion (the error vector has exactly three entries equal to 1), while the Problem as printed asks for the first.

## Results

**Theorem 1 (q even).** Let q = 2ⁿ and let b ∈ F_q have absolute trace 1 (so y² = y + b is irreducible). Then (a, b) = (1, b) is good for distinct triples, and when n is even it is good. Some such y is a primitive element of F_{q²}, so the Bose–Chowla construction applies.

So the authors' conjecture holds. For distinct triples, every power of 2 works. For the Problem as printed, with repeated i, j, k allowed, the conjecture still holds, because every power of 4 works.

**Theorem 2 (q odd).** For odd q ≥ 29 no pair (a, b) is good, even for distinct triples. With an exact search for odd q ≤ 27: good pairs for distinct triples exist only for q = 3, 5, 9, and a good pair (repeats allowed) exists for no odd q.

**Corrected evaluation of the computer claim.** In particular the statement that good a, b exist for the primes 11, 13, 17, 19, 23 does not hold under either reading (exhaustive search over all irreducible y² = ay + b, script below). Their statement for F₅ and F₇ agrees with the printed (repeats allowed) reading.

## Reduction to a plane curve

Let K = F_{q²}, y ∈ K \ F_q, ȳ = y^q, T = y + ȳ, N = yȳ, c = y − ȳ ≠ 0, and L = y + F_q (which does not contain 0). For w ∈ K\*, w ∈ L iff w − y ∈ F_q iff w − w^q = c.

Take x₁ = y + s, x₂ = y + t (s, t ∈ F_q) and w = 1/(x₁x₂). With A(s) = (y+s)(ȳ+s) = s² + Ts + N ∈ F_q[s], multiplying w − w^q = c by A(s)A(t) gives

(ȳ+s)(ȳ+t) − (y+s)(y+t) = c·A(s)A(t), and the left side is (ȳ−y)(T+s+t) = −c(T+s+t).

So **x₃ = 1/(x₁x₂) lies in L iff A(s)A(t) + s + t + T = 0.** (★)

Solutions (i, j, k) of the Problem are exactly the triples (s, t, u) with x₁x₂x₃ = 1, and u is determined by (s, t). The relation is symmetric, so each pair of a triple satisfies (★).

## Proof of Theorem 1

Characteristic 2, T = 1 (so the irreducible polynomial is y² + y + b, i.e. a = 1, b = N, and Tr(b) = 1 makes it irreducible). Write P(s) = s² + s + b. Then (★) reads P(s)P(t) + s + t + 1 = 0. Fix s, put α = P(s) (nonzero, as P has no root in F_q) and β = α + 1. As an equation in t:

α t² + β t + (αb + s + 1) = 0.

*Case β ≠ 0.* Put t = (β/α) z. This gives z² + z + g = 0 with g = α(αb + s + 1)/β². Using α = β + 1:

α(αb + s + 1) − bβ² = b + α(s+1) = s³ + s + bs = s(s² + 1 + b) = s(β + s),

so g = b + s/β + (s/β)². Hence Tr(g) = Tr(b) = 1, and z² + z + g has no root in F_q. No t exists.

*Case β = 0,* i.e. s² + s = b + 1, which is solvable only if Tr(b+1) = 1 + n ≡ 0, i.e. n odd. Then the equation is t² = b + s + 1 = s², so t = s.

So every solution has s = t. For n even there is none at all; for n odd every solution is degenerate (in fact x₁ = x₂ = x₃ = ω with ω³ = 1, since then x₁²x₃ = 1 and the third element is again s). This proves the "good" claims.

Goodness is invariant under y ↦ y + e (e ∈ F_q), which keeps L and T (characteristic 2). So every y with y + y^q = 1 works. By S. D. Cohen, *Primitive elements and polynomials with arbitrary trace*, Discrete Math. 83 (1990) 1–7, F_{q²} has a primitive element of any prescribed nonzero trace over F_q. So some primitive y has y + y^q = 1, as needed for the d_i. (The script confirms a primitive choice for q ≤ 64.) ∎

## Proof of Theorem 2

q odd. Put s = σ − T/2, t = τ − T/2. Then A(s) = σ² − δ with δ = c²/4, a non-square in F_q (c² ∈ F_q, c ∉ F_q), and s + t + T = σ + τ. So (★) becomes

F(σ, τ) := (σ² − δ)(τ² − δ) + σ + τ = 0.

For σ ∈ F_q the coefficient σ² − δ is nonzero, so the number of τ ∈ F_q with F = 0 is 1 + η(Δ(σ)), where η is the quadratic character and

Δ(σ) = 1 + 4(σ² − δ)(δσ² − σ − δ²) = 4δσ⁴ − 4σ³ − 8δ²σ² + 4δσ + 4δ³ + 1.

*Δ is not a constant times a square.* If Δ = 4δ(σ² + h₁σ + h₀)², comparing coefficients gives σ³: h₁ = −1/(2δ); σ¹: h₀ = −δ; σ²: −8δ² = 4δ(h₁² + 2h₀) = 1/δ − 8δ², impossible. By Weil's bound for quadratic character sums, |Σ_σ η(Δ(σ))| ≤ 3√q. So the curve has

#{(σ, τ) ∈ F_q² : F = 0} = q + Σ_σ η(Δ(σ)) ≥ q − 3√q

points.

*Degenerate points.* A point with σ = τ needs (σ² − δ)² + 2σ = 0: at most 4 points. A point whose third element equals σ (or τ) means x₁²x₂ = 1 (or x₂²x₁ = 1). Then (σ, σ) (or (τ, τ)) lies on the curve, so that coordinate is one of the same ≤ 4 roots, and the point is determined by it: at most 4 + 4 points. In all, at most 12 points are degenerate.

For q ≥ 29, q − 3√q > 12, so a point with three distinct coordinates exists, i.e. distinct i, j, k with (y+i)(y+j)(y+k) = 1, for every irreducible y² = ay + b. The cases q ≤ 27 are the exact search. ∎

## Checks (computed)

`check.py` (exhaustive, finite-field arithmetic from scratch; output in `check_output.txt`) counts good pairs for q = 2, 4, …, 64 and every odd prime power q ≤ 27:

- q even: a = 1 always good for distinct triples, and good with repeats exactly for n even. The total number of good pairs for distinct triples is 1, 6, 16, 24, 16, 96. A primitive y is available in every case.
- q odd: good pairs for distinct triples exist only for q = 3 (3 pairs), 5 (5) and 9 (18). With repeats allowed, there are none for any odd q ≤ 27.

## Scope

- Proved: Theorems 1 and 2, the second for q ≥ 29.
- Computed: odd q ≤ 27, and the confirmations for q ≤ 64.
- Not addressed: for odd n with repeats allowed, there were no good pairs at q = 2, 8, 32. Whether that holds for all odd n is not proved.
- What the theorems give for A_K(n,5): the paper's modulo-3 refinement is now available whenever n − 2 is a power of 2 (and for n − 2 ∈ {3, 5, 9}). For odd n − 2 it is available only when n − 2 ∈ {3, 5, 9} (distinct triples), and with repeats allowed it is available for no odd prime power.
- Earlier work: no later paper or online write-up on this Problem was found, after checking these sources:
  - citing papers on Kendall τ codes, including arXiv 2303.02349, 2404.15126 and 2406.06029;
  - a 2019 survey talk by Y. Yang;
  - GitHub code search;
  - open-problem catalogs.
  
  The published DCC version was not read.

## Lean check

`KendallTauField.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound).

**Checked in Lean, with nothing assumed.**

- `sol_iff`: the printed system holds exactly when (y+i)(y+j)(y+k) = 1 in any extension field where y² = ay + b and y is not in F_q.
- `good_distinct`, `good_even` and `irr_of_Tr` (Theorem 1): let q = 2ⁿ with n ≥ 1, a = 1, and b of absolute trace 1. Then y² = y + b is irreducible, and the pair is good for distinct triples. It is good with repeats allowed when n is even. `theorem1` states that such pairs exist for every q = 2ⁿ. Lean proves this directly from the two equations of the Problem, with the trace argument above.
- `conjecture`: the set of prime powers q for which a good pair exists (as printed, repeats allowed) is infinite.
- `no_good_concrete`: for q = 11, 13, 17, 19 and 23, no pair is good under either reading. For every irreducible y² = ay + b, Lean checks a stored solution with distinct i, j, k.

**Not in Lean.**

- Theorem 2 for odd q ≥ 29. It uses Weil's bound for character sums, which Mathlib does not have, so it stays a hand proof.
- The search over the other odd q ≤ 27 (including 3, 5, 9, 25, 27) and the even-q counts are done by the script only.
- The primitive-element remark uses Cohen's theorem, which is cited and not formalised.
