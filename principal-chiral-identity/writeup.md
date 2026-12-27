# The identity behind the free energy of the principal chiral field at finite N

**AI-assisted proof (Claude)**

## The question

M. Mariño and T. Reis, *Renormalons in integrable field theories*, JHEP 04 (2020) 160, [arXiv:1909.12134](https://arxiv.org/abs/1909.12134), Section 2.

The principal chiral field is a two-dimensional quantum field theory whose field takes values in SU(N). It shares asymptotic freedom and a mass gap with the theory of the strong force, and its spectrum is known exactly. If it is coupled to a field h acting on chosen charges q_1, …, q_N, the free energy can be computed in two independent ways: from the exact Bethe ansatz, and from one-loop perturbation theory. For the charges of Fateev, Kazakov and Wiegmann,

    q_k = cos(πΔ(k - 1/2)) / cos(πΔ/2),   Δ = 1/N,   k = 1, …, N,

the two answers agree only if (their Eq. (2.102))

    Σ_{1≤i<j≤N} (q_j - q_i)² ( log|q_j - q_i| - 1/2 )
        = 1 / (2 (Δ cos(πΔ/2))²) · { log( √e / (2 cos(πΔ/2)) ) - (Δ/2) η_Δ },

    η_Δ = ψ(1 + Δ/2) + ψ(1 - Δ/2) + 2γ,

where ψ is the digamma function and γ is Euler's constant. The authors write: "We do not have an analytic proof of this identity, but we have checked it for many values of N."

## The result

**The identity holds for every N ≥ 2.** So the constant terms of the two calculations, Eqs. (2.98) and (2.99) of the paper, agree exactly for every N.

What was known: Fateev, Kazakov and Wiegmann (hep-th/9403099, Eqs. (53) and (54)) evaluated the sums in the limit N → ∞ and concluded that their choice of field and the earlier choice of Balog, Naik, Niedermayer and Weisz give the same ratio of the mass to the scale Λ. The identity is what is needed for the same conclusion at each finite N.

This is a mathematical identity that comes from physics. It confirms that two published calculations agree. It does not derive either of them: the Bethe ansatz equations, the one-loop formula and the mass gap relation are taken from the literature. It makes no new prediction about nature.

## Proof

Put M = 2N, x_k = cos(π(k - 1/2)/N), and for integers m

    s(m) = sin²(πm/M),   L(m) = log|2 sin(πm/M)|.

Both are even and have period M, and s(m)L(m) is read as 0 when M divides m.

**Step 1: the double sum becomes a single sum.** The product formula for a difference of cosines gives

    |x_j - x_i| = 2 |sin(π(i+j-1)/M)| · |sin(π(j-i)/M)|,

so

    (x_j - x_i)² log|x_j - x_i| = 4 s(i+j-1) s(j-i) [ L(i+j-1) + L(j-i) ] - (log 2)(x_j - x_i)².

Sum the bracketed term over all i, j from 1 to N. This is twice the sum over pairs, since the term is symmetric and vanishes for i = j. The substitution j → 1 - j exchanges |i+j-1| and |j-i|. Hence the part with L(i+j-1) is the part with L(j-i) continued to j = 1-N, …, 0, and for each i

    Σ_{j=1}^{N} s(i+j-1) s(j-i) [ L(i+j-1) + L(j-i) ] = Σ_{m mod M} s(m + 2i - 1) s(m) L(m).

For N ≥ 2, Σ_{i=1}^{N} s(m + 2i - 1) = N/2 for every m, because s(m) = 1/2 - cos(2πm/M)/2 and the cosines cancel. Therefore, using also Σ_{i<j}(x_j - x_i)² = N²/2,

    Σ_{i<j} (x_j - x_i)² log|x_j - x_i| = N Σ_{m=1}^{M-1} s(m) L(m) - (N²/2) log 2.

**Step 2: split the single sum.** With s(m) = (1 - cos(2πm/M))/2 and the product formula ∏_{m=1}^{M-1} 2 sin(πm/M) = M,

    Σ_{m=1}^{M-1} s(m) L(m) = (1/2) log M - C/2,   C = Σ_{m=1}^{M-1} cos(2πm/M) log(2 sin(πm/M)).

**Step 3: C is a digamma value.** This is a case of Gauss' digamma theorem:

    ψ(1/M) + ψ(1 - 1/M) = -2γ - 2 log M + 2C.

With ψ(1 + 1/M) = ψ(1/M) + M and Δ/2 = 1/M this says

    η_Δ = 2N - 2 log(2N) + 2C.

(A proof of the theorem: write 1/(n + 1/M) and 1/(n + 1 - 1/M) with n < K as the terms of Σ 1/k over k ≤ MK with k ≡ ±1 mod M, select these k with sums of cosines, and use Σ_k cos(kθ)/k = -log|1 - e^{iθ}| and the limits that define ψ and γ as K → ∞.)

**Step 4: put together.** Steps 1 to 3 give

    Σ_{i<j} (x_j - x_i)² log|x_j - x_i| = N²/2 - (N/4) η_Δ - (N²/2) log 2.

Since q_j - q_i = (x_j - x_i)/cos(πΔ/2), subtracting (log cos(πΔ/2) + 1/2) N²/2 and dividing by cos²(πΔ/2) gives the identity. ∎

## What the Lean file proves

`PrincipalChiral.lean` (Lean 4.36.0, Mathlib v4.36.0) has no `sorry` and uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. Nothing is assumed.

- `PCF.main`: Eq. (2.102) for every N ≥ 2, with ψ defined as Γ'/Γ.
- `PCF.sum_sq`: Eq. (2.101), Σ cos²(πΔ(k - 1/2)) = 1/(2Δ).
- `PCF.free_energy_match`: the right-hand sides of (2.98) and (2.99), without their error terms, are equal for every N ≥ 2 and every value of log(h/m) + (1/2) log log(h/m).
- `PCF.gauss`: ψ(1/M) + ψ(1 - 1/M) as a finite sum, for every M ≥ 2. Mathlib does not have Gauss' digamma theorem, so it is proved here from the limit formula for ψ.
- `PCF.eta_eq`: η_{1/N} as a finite sum of elementary functions.

Lean does not cover the physics that leads to (2.98) and (2.99).

## Numerical check

`check.py` compares both sides of the identity and each step of the proof with 40 digits for N = 2 to 30, 50 and 80. The output is in `check_output.txt`.

## Earlier work

The proof uses only classical facts. The result is modest in depth: once the sum over pairs is unfolded, it reduces to Gauss' theorem.

Searched on 26 December 2026: GitHub issues, pull requests and code, DataCite (which includes Zenodo and arXiv), the web, T. Reis' thesis (arXiv:2209.15386), and the follow-up papers arXiv:2102.03078, 2111.11951, 2205.04495, 2302.08363 and 2312.04801. No proof of the identity was found. The published JHEP version of the paper was not read; the quotation is from the arXiv version.
