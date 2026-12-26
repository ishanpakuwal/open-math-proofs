# Eventual monotonicity of the proportion of permutations with order coprime to m (Bamberg–Glasby–Harper–Praeger, Question 5)

**AI-assisted proof (Claude)**

## The question

J. Bamberg, S. P. Glasby, S. Harper and C. E. Praeger, *Permutations with orders coprime to a given integer*, arXiv:1807.10450, Electron. J. Combin. 27(1) (2020) #P1.6.

Let ρ(n, m) be the proportion of permutations in Sym(n) whose order is coprime to m. Put θ = φ(m)/m and

  f(n, m) = ρ(n, m) · (n/m)^{1−θ}.

> **Question 5.** Let m be a positive square-free integer. Does there exist an integer a_0 such that for each b the sequence (f(am + b, m))_{a ≥ a_0} is monotonic?

The published version proves this for prime m (Theorem 8), where ρ(n, p) depends only on ⌊n/p⌋. It leaves the composite case open.

## Result

**Theorem.** Yes, for every square-free m ≥ 2. For each residue b, the sequence (f(am + b, m))_a is eventually strictly monotone. (For prime m this is the authors' Theorem 8. The proof below covers m with at least two prime factors.)

The proof is not effective. The threshold a_0 can be large: numerically, the last change of direction is near n ≈ 10,300 for m = 14 and n ≈ 27,900 for m = 30 (`check.py`).

## Proof

Let m be square-free with at least two prime factors. A permutation has order coprime to m exactly when all its cycle lengths are coprime to m. So

  C(x) := Σ_n ρ(n, m) x^n = exp( Σ_{(k,m)=1} x^k/k ) = Π_{d|m} (1 − x^d)^{−μ(d)/d}.

**Singularities.** C is analytic in |x| < 1. It continues analytically across the unit circle except at the roots of unity ζ whose order e divides m, so it is Δ-analytic at each of them. Near such a ζ, only the factors with e | d vanish, so

  C(x) = (1 − x/ζ)^{γ_e} · (analytic and nonzero near ζ), where γ_e = −Σ_{e|d|m} μ(d)/d = −μ(e) φ(m/e)/m.

In particular γ_1 = −θ. For e > 1 we have 0 < φ(m/e) < m, so γ_e is never an integer.

By Flajolet–Odlyzko singularity analysis, for every K,

  ρ(n, m) = Σ_{ζ} ζ^{−n} Σ_{j<J} c_{ζ,j} n^{−γ_{ord ζ} − 1 − j} + O(n^{−K}).   (∗)

Fix a residue b mod m. Every factor ζ^{−n} is then constant along n ≡ b. Multiplying by (n/m)^{1−θ}, we get that along n ≡ b,

  f(n, m) = Σ_{s ∈ S} c_s(b) n^{−s} + O(n^{−K}),

where S is a discrete set of exponents. Each exponent is either

* k ∈ Z_{≥0}, from ζ = 1, or
* γ_e + θ + k (k ≥ 0), from ζ of order e > 1.

**These two families never share an exponent.**

* If μ(e) = 1 (so e has at least two primes and φ(e) ≥ 2), then γ_e + θ = (φ(m) − φ(m/e))/m lies strictly between 0 and θ < 1.
* If μ(e) = −1, then γ_e + θ = (φ(m) + φ(m/e))/m = φ(m/e)(φ(e) + 1)/m. This is positive and less than 1: φ(m/e) ≤ m/e and φ(e) + 1 ≤ e, with equality in both only when m/e = 1 and e is prime, that is, when m is prime, which is excluded.

So no exponent γ_e + θ + k is an integer.

**The ζ = 1 family has a nonzero correction term.** Write C(x) = (1 − x)^{−θ}H(x), with H analytic near 1. The ζ = 1 part of (∗) gives f the terms λ + Σ_{k≥1} A_k n^{−k}, with λ > 0. Suppose all A_k = 0. Then near 1 the ζ = 1 part of ρ(n, m) has the same asymptotic series as λ' n^{θ−1}. That is the coefficient sequence of λ' Li_{1−θ}(x), whose singular part at 1 is λ'Γ(θ)(−log x)^{−θ} = (1−x)^{−θ}·(analytic).

The transfer from germs (1−x)^{−θ}g(x), with g analytic, to coefficient asymptotics is injective. Indeed, (1−x)^{j−θ} gives leading term n^{θ−j−1}/Γ(θ−j), and Γ(θ−j) is finite and nonzero because θ ∉ Z. So H(x) = λ'Γ(θ)((1−x)/(−log x))^{θ} near x = 1. Both sides are analytic on (0, 1], so the identity holds on all of (0, 1]. Now let x → 0⁺: the left side tends to H(0) = 1 and the right side tends to 0. This is a contradiction. So some A_k with k ≥ 1 is nonzero.

**Conclusion.** Because the families do not overlap, the nonzero term A_k n^{−k} cannot be cancelled by the ζ ≠ 1 terms. So in every class b, the expansion of f(n, m) − λ has a first nonzero term c n^{−s}, with s > 0. Choose K > s + 1 and difference (∗) termwise: f(n + m) − f(n) = −s c m n^{−s−1}(1 + o(1)) along n ≡ b. This has eventually constant sign, so (f(am + b, m))_a is eventually strictly monotone. ∎

**Remark.** The same argument shows the limit λ = κ_m/m^{1−θ} is the same for every b (Pouyanne). The periodic terms (from ζ ≠ 1 with μ(e) = 1) decay like n^{−(φ(m)−φ(m/e))/m}. That is slower than 1/n, and it explains the slow, class-dependent approach in the authors' figures.

## Checks (`check.py`, output in `check_output.txt`)

Exact recurrence n·ρ(n) = Σ_{k ≤ n, (k,m)=1} ρ(n − k), in floating point, up to n = 30,000, for m = 6, 10, 14, 15, 21, 30. Every residue class ends monotone. The last change of direction is at n ≈ 503, 1,889, 10,275, 989, 4,367 and 27,863 respectively. This illustrates that a_0 exists but can be large, and it is not part of the proof.

## Earlier claims

The published EJC version still poses Question 5, with the prime case as its Theorem 8. Searches found no later answer: web search; GitHub code search (arXiv number, title words; the hits were only the authors' homepages); Zenodo; the 10m-u catalog; and the kolinhuang0427/open-math-results list.

## Lean check

`CoprimeOrder.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound).

**Checked in Lean, with nothing assumed.**

- `CopPerm.eventually_strict`: for every square-free m ≥ 2 and every b, the sequence a ↦ f(am + b, m) is strictly increasing or strictly decreasing from some point on. This includes prime m, so the paper's Theorem 8 is not used as an input.
- `CopPerm.question5`: for every square-free m (m = 1 included) one a₀ serves all residues b < m at once, which is the question as asked.

Here ρ(n, m) is defined by counting the permutations of n points whose order is coprime to m, and f(n, m) = ρ(n, m)(n/m)^{1−φ(m)/m}.

**The Lean route differs from the text above in three places.**

- Singularity analysis is replaced by partial fractions of formal power series, with an explicit O(n⁻⁵) remainder.
- The text shows by contradiction that some correction A_k from ζ = 1 is nonzero. Lean finds the first one directly: there is no 1/n term, and the 1/n² term is a nonzero multiple of Π_{p|m}(1 − p).
- For prime m, Lean uses the product formula for ρ and compares p-th powers of consecutive terms.

**Not in Lean.** The numerical thresholds in `check.py`.
