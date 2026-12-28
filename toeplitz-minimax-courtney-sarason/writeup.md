# Courtney–Sarason's Toeplitz mini-max constants: c\_N > π/2 for every N ≥ 2

**AI-assisted proof (Claude)**

## The question

D. Courtney and D. Sarason, "A mini-max problem for self-adjoint Toeplitz matrices",
Math. Scand. 110 (2012), arXiv:1009.2553, Section 8:

> **Question 1.** Is c\_N > π/2 for all N > 1?
>
> **Question 2.** Does c\_N increase strictly as N increases?

They conjecture yes to both. They proved c\_N > π/2 for N = 2, …, 7 with explicit step functions
(only N = 3 fully by hand). Their Proposition 7.1 gives c\_{kN} ≥ c\_N, so they get the inequality
for every N divisible by one of 2, …, 7, that is, "for infinitely many N".

**Definitions** (from the paper). Let T\_{N+1} be the self-adjoint (N+1)×(N+1) Toeplitz matrices,
viewed as operators on P\_N, the polynomials of degree at most N in L²(T). For f ∈ L∞(T), A\_{f,N} is the
compression to P\_N of multiplication by f; its matrix is (f̂(j−k))\_{j,k=0..N}. For A ∈ T\_{N+1}, c\_A is the
least L∞ norm of an f with A\_{f,N} = A. Then c\_N = max over A ≠ 0 of c\_A/‖A‖ (the paper shows the maximum
is attained). An *alternating step function of height 1 and order n* takes the values 1 and −1
alternately on 2n arcs that partition T.

## Result

**Theorem 1 (answers Question 1: yes).** c\_N > π/2 for every N ≥ 2. More precisely,
c\_N ≥ 1.6185 for every N ≥ 2 with N ≠ 3, and c\_3 ≥ 1.6823.

**Theorem 2 (towards Question 2).** c\_N ≥ c\_M whenever N ≥ M². So c\_N converges, and
lim c\_N = sup\_N c\_N ≤ 2√2. (The bound 2√2 is Timotin's, by a rearrangement of an argument of Bakonyi and Timotin, and is quoted in the
journal version of the paper. The arXiv version has 2 in its place.)

Question 2, strict increase for every N, stays open.

**Theorem 1 is proved completely in Lean** (`lean/Toeplitz.lean`, theorems `CS.courtney_sarason_q1`
and `CS.courtney_sarason_q1'`), by a second route that needs none of the paper's minimisation theory; see
"The Lean proof" below. That route gives c\_N ≥ 1.6171 for N ≠ 3 and c\_3 ≥ 1.6615.

## Proof

**Fact (Courtney–Sarason, Section 4 and Theorem 5.1).** Every alternating step function ψ of height 1
and order n ≤ N is the unique minimal-norm inducer of A\_{ψ,N}. So c\_{A\_{ψ,N}} = 1, and therefore

  c\_N ≥ 1/‖A\_{ψ,N}‖.  (1)

Here is why. Theorem 5.1 writes ψ = (2/π) Arg((1+ω)/(1−ω)) for a Blaschke product ω of order n. The
paragraph after Theorem 4.2 shows that, for any Blaschke product of order n ≤ N, this function is
the minimizer for its own compression to P\_N.

**Lemma (block splitting).** Let f be an alternating step function of height 1 and order at most M. Let k ≥ 1
and put g(e^{iθ}) = f(e^{ikθ}). If kM ≤ N and ⌊N/k⌋ ≤ M, then g is an alternating step function of order
at most kM ≤ N, and ‖A\_{g,N}‖ ≤ ‖A\_{f,M}‖.

*Proof.* ĝ(m) = f̂(m/k) if k divides m, and 0 otherwise. So the entry (j, j') of A\_{g,N} is zero unless
j ≡ j' (mod k). For l = 0, …, k−1, the span S\_l of the monomials z^j with 0 ≤ j ≤ N and j ≡ l (mod k)
is therefore invariant, and A\_{g,N} is the orthogonal direct sum of its restrictions to the S\_l. On S\_l,
with basis z^{l+ki} (i = 0, …, s\_l − 1), the matrix is (f̂(i−i'))\_{i,i'}. That is the Toeplitz matrix
A\_{f,s\_l−1}, a leading principal submatrix of A\_{f,M}, because s\_l = ⌊(N−l)/k⌋ + 1 ≤ ⌊N/k⌋ + 1 ≤ M + 1.
Hence ‖A\_{g,N}‖ = max\_l ‖A\_{f,s\_l−1}‖ ≤ ‖A\_{f,M}‖. ∎

(Courtney and Sarason's Proposition 7.1 is the case N = kM. Taking the floor is what reaches every N.)

**Base witnesses.** Let ψ₂ be the step function of order 2 with jumps at 1.2035, 1.6310, 3.5253 and 5.5924
(radians). Let ψ₃ be the one of order 3 with jumps at 0.1559, 0.4982, 1.8976, 3.2977, 3.6392 and 5.0390.
In both, ψ = +1 on the arc from the first jump to the second. A 60-digit computation
(`check_base_cases.py`) gives

  ‖A\_{ψ₂,2}‖ = 0.617839… < 2/π = 0.636619…,  ‖A\_{ψ₃,3}‖ = 0.594411… < 2/π.

The margins (0.019 and 0.042) are far larger than any rounding error. These witnesses are close to the
optimal step functions in the paper's Section 7 (c₂ ≈ 1.6185, c₃ ≈ 1.6825). For N = 3 the paper also has
a proof by hand, c₃ ≥ 3π/(4√2) > π/2.

**Proof of Theorem 1.** For N = 3 use ψ₃ and (1). For N ≥ 2 with N ≠ 3, put k = ⌊N/2⌋ ≥ 1. If N = 2k,
then ⌊N/k⌋ = 2. If N = 2k+1 with k ≥ 2, then ⌊N/k⌋ = 2 as well. In both cases 2k ≤ N, so the Lemma with
f = ψ₂ and M = 2, together with (1), gives c\_N ≥ 1/‖A\_{ψ₂,2}‖ ≥ 1.6185 > π/2. ∎

(`check_block_lemma.py` confirms numerically, for N = 2, …, 30, that ‖A\_{g,N}‖ is exactly ‖A\_{ψ₂,2}‖.)

**Proof of Theorem 2.** Let f be an extremal step function for c\_M, so that 1/‖A\_{f,M}‖ = c\_M; it exists
by Theorem 4.2 and the attained maximum. Let N ≥ M², k = ⌊N/M⌋ ≥ M, and N = kM + r with 0 ≤ r < M ≤ k.
Then kM ≤ N and ⌊N/k⌋ = M + ⌊r/k⌋ = M. By the Lemma and (1), c\_N ≥ 1/‖A\_{f,M}‖ = c\_M. Hence
lim inf c\_N ≥ c\_M for every M, so lim inf c\_N ≥ sup c\_M ≥ lim sup c\_N. ∎

## The Lean proof (a duality route)

This proof uses only the definition of c\_A. It keeps the block structure of the Lemma, but replaces
the step-function witnesses by explicit matrices, and replaces the minimisation theory by a lower
bound through duality.

**Duality bound.** Let T(θ) = Σ\_{j=0}^{M} τ\_j cos(kjθ) with real τ\_j and kM ≤ N. If f induces the
Toeplitz matrix with entries b(m), then ∫\_{−π}^{π} f T = π Σ\_j τ\_j (b(kj) + b(−kj)) =: P. Since
|∫ f T| ≤ ‖f‖∞ ∫|T|, every inducer has ‖f‖∞ ≥ |P| / ∫|T|, so c\_A ≥ |P| / ∫\_{−π}^{π}|T|. Also
∫|T(kθ)| = ∫|T(θ)|, because |T| has period 2π.

**N ≠ 3.** Put k = ⌊N/2⌋, so that 2k ≤ N < 3k. Let b(0) = −1/3, b(±k) = −2/3, b(±2k) = 2/3, and
b(m) = 0 otherwise. For x ∈ ℂ^{N+1} (with x\_j = 0 for j > N),

  x\* A x = −‖x‖² + (2/3) Σ\_{c<k} |x\_c − x\_{c+k} + x\_{c+2k}|².

This is the block structure of the Lemma written out: each block is the 3×3 (or smaller) matrix
(2/3) n nᵀ − I with n = (1, −1, 1). Since |u − v + w|² ≤ 3(|u|² + |v|² + |w|²), we get |x\* A x| ≤ ‖x‖²,
so ‖A‖ ≤ 1. For the lower bound take T(θ) = t₂(kθ) with

  t₂(θ) = (cos θ − cos(π/12)) (cos θ + 1/2),

whose zeros are ±π/12 and ±2π/3. Here P = π(5 cos(π/12) − 1)/3 and ∫|t₂| = 2.47984 (exact
antiderivative on the five sign intervals), so c\_A ≥ 1.6171 > π/2.

**N = 3.** Let a(±1) = −1, a(±3) = 1, and a(m) = 0 otherwise. Then A² = 2I, so ‖A‖ = √2; in Lean,
√2 I ∓ A = (√2 I ∓ A)² / (2√2) gives |x\* A x| ≤ √2 ‖x‖². Take t₃(θ) = cos θ (cos²θ − cos²(π/12)).
Then P = π√3/2 and ∫|t₃| = 16s³/3 − 4s² + 4/3 with s = sin(π/12), about 1.15785. So
c\_A/‖A‖ ≥ 1.6615 > π/2.

These witnesses came from a small semidefinite search over cosine polynomials whose zeros sit at
multiples of π/12, and were then checked exactly.

**Lean statement.** `Induces N a f` says that f is integrable on (−π, π] and that its Fourier
coefficients (1/2π)∫ f(θ) e^{−imθ} dθ equal a(m) for |m| ≤ N. `cA N a` is the infimum of the essential
supremum of |f| over all such f (functions that are not essentially bounded count as ∞). `toep N a` is
the matrix (a(j − l))\_{j,l=0..N}. The main theorem says: for every N ≥ 2 there are a self-adjoint
(a(−m) = conj a(m)), non-zero coefficient sequence a and r > 0 with ‖A x‖₂ ≤ r‖x‖₂ for all x (so
‖A‖ ≤ r) and c\_A > (π/2) r. Hence c\_A/‖A‖ > π/2, and c\_N > π/2. The file has 772 lines, uses only the
standard axioms (propext, Classical.choice, Quot.sound), no `sorry`, no `native_decide`, and compiles
in about 20 seconds with Lean 4.36.0 and Mathlib.

Duality gives nothing new on Question 2: it bounds each c\_N from below, but strict growth needs an
upper bound for c\_N as well.

## What is proved, computed, and open

- Proved in Lean: Theorem 1 (c\_N > π/2 for every N ≥ 2), by the duality route.
- Proved by hand: the Lemma and Theorem 2; Theorem 1 by the step-function route, given the two
  base norms.
- Computed: the two step-function base norms (60-digit arithmetic, margins of 0.019 and 0.042).
  The Lean proof does not use them.
- Open: Question 2 (strict increase for every N).

## Earlier work and claims search

- The block idea is the paper's own Proposition 7.1 (the case N = kM); the Lean proof uses it too. The new step is to take
  k = ⌊N/M⌋ and note that every block is a principal submatrix of A\_{f,M}.
- We found no earlier answer. The search, on 28 December 2026, covered GitHub issues, READMEs and code, DataCite and Zenodo
  records, the web, and the 8 works that OpenAlex lists as citing the paper. Five of them were searched by text and do not
  treat Question 1: Gómez-Serrano, Ortega-Cerdà and Tamura, arXiv 2612.11148, which uses the paper's conformal-map method for
  a different problem; Qiu and Wang, arXiv 2001.06179; Alshammari and Lykova, arXiv 2101.02306; Chalendar, Gorkin, Partington and Ross,
  *Clark measures and a theorem of Ritt* (2018); and Shmalo, Zenodo 23329811.
  Sarason's *Self-adjoint truncated Toeplitz operators on finite-dimensional model spaces* (2012) was read in part; it mainly
  treats the two-dimensional case. Gu and Ma, *Truncated Hankel operators on model spaces* (2024), was judged by title.

## Files

- `check_base_cases.py`: the two base norms in 60-digit arithmetic (mpmath).
- `check_block_lemma.py`: numerical check of the Lemma for N = 2, …, 30.
- `lean/Toeplitz.lean`: complete Lean proof of Theorem 1. Check with
  `lake env lean Toeplitz.lean` inside a Mathlib project (Lean 4.36.0).
