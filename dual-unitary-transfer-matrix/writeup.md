# A conjecture on entanglement in dual-unitary circuits: false as stated, true for eigenvalues

**AI-assisted proof (Claude)**

## The question

I. Reid and B. Bertini, "Entanglement barriers in dual-unitary circuits", Phys. Rev. B 104, 014301 (2021), arXiv:2103.12794, study how the entanglement of a part of a quantum system rises and falls after a sudden change. For one class of circuits (swap gates, with a "solvable" initial state built from a unitary matrix W) they reduce the late-time Rényi entropies to the high powers of a matrix M_n. In Appendix B they conjecture that for all W

  (i) ‖M_n‖∞ = d²,

and that for almost all W

  (ii) ‖M_n − d² |R⟩⟨L| / ⟨L|R⟩ ‖∞ < d².

Here |R⟩ and ⟨L| are explicit right and left eigenvectors with eigenvalue d². The paper defines ‖A‖∞ as the largest singular value of A.

They write M_n = N_n ⊗ N_n\*. The matrix N_n acts on operators a on n sites of dimension χ:

  N_n(a) = Tr_odd [ (W†)^{⊗n} (a ⊗ Π) W^{⊗n} ],

where W is a unitary on C^χ ⊗ C^d, Π is the cyclic shift of the n sites of dimension d, and the trace is over those sites. They note that (i) would follow from the trace inequality

  (B21) |tr[ (W†)^{⊗n} (a ⊗ Π) W^{⊗n} (a† ⊗ 1) ]| ≤ d tr[a a†],

which they tested numerically for n = 1, 2, 3, 4 and could not prove.

## Result

1. **As stated, (i) is false, and so is (B21).** The swap gate W violates both for all n ≥ 2 and d ≥ 2. For every n ≥ 2, (i) also fails for almost every W whenever χ ≥ 2 and χ divides d or is a power of d. This includes χ = d.
2. **For eigenvalues, (i) is true.** For every unitary W, every χ, d and every n ≥ 1, the largest modulus of an eigenvalue of N_n is exactly d. So for M_n it is exactly d².
3. **For eigenvalues, (ii) is true** whenever χ divides d or is a power of d (this includes χ = d). For almost every W, d² is a simple eigenvalue of M_n and all others are smaller in modulus.

The paper uses the conjecture only to get the behaviour of high powers, M_n^x ≃ d^{2x} |R⟩⟨L|/⟨L|R⟩. That needs only the eigenvalue version, so results 2 and 3 are enough for it, for each fixed n, for almost every W and for the pairs (χ, d) listed. For those, the paper's entropy formula (81) is not affected by the failure of the norm version. For the other pairs that step is still unproved.

These are mathematical statements that come from a model in quantum many-body physics.

## Why it is false as stated

Let W be the swap gate, so χ = d. Conjugating with W^{⊗n} exchanges the two groups of sites, so

  N_n(a) = Tr_odd[Π ⊗ a] = tr(a) Π.

*Singular values.* Take a = 1. Then N_n(1) = dⁿ Π. In the Hilbert–Schmidt norm, 1 and Π have the same length, so the largest singular value is at least dⁿ, which is more than d when n ≥ 2.

*The inequality (B21).* Take a = 1 + Π. Since tr Π = d and ΠΠ† = 1, the left side is (dⁿ + d)² and the right side is 2d(dⁿ + d). The left side is larger exactly when dⁿ > d. For n = d = 2 this is 36 against 24.

*Almost every W.* The trace satisfies tr N_n(a) = d tr a (shown below). Suppose the largest singular value of N_n were at most d. Then

  ‖N_n(1) − d·1‖² = ‖N_n(1)‖² − 2d tr N_n(1) + d²‖1‖² ≤ d²‖1‖² − 2d²‖1‖² + d²‖1‖² = 0,

so N_n(1) = d·1, and 1 is an eigenvector with eigenvalue d. The cyclic shift Π_χ of the n sites of dimension χ is always another one: W^{⊗n} commutes with the simultaneous shift Π_χ ⊗ Π, so

  N_n(Π_χ) = Tr_odd[Π_χ ⊗ Π] = d Π_χ.

(This is the paper's explicit eigenvector.) For n ≥ 2 and χ ≥ 2, 1 and Π_χ are linearly independent, so d would not be a simple eigenvalue. But by result 3 it is simple for almost every W, for the pairs (χ, d) listed there. So for those pairs the largest singular value is more than d for almost every W.

In our tests, random operators a stay far below the bound even when it is violated (part 3 of `check.py`). This may be why the violation was not seen.

## Proof for eigenvalues

**A second way to write N_n.** Follow the d-dimensional sites instead of the χ-dimensional ones. For u, v, s, t in {1, …, χ} let T(u,v,s,t) be the d × d matrix

  T(u,v,s,t) = W_{v,t} (W_{u,s})†,

where W_{v,t} is the d × d block of W. Because Π links each odd site to the next one,

  N\_n(a)\_{s,t} = Σ\_{u,v} a\_{u,v} · Tr[ T(u\_n,v\_n,s\_n,t\_n) ⋯ T(u\_1,v\_1,s\_1,t\_1) ].

**Powers have the same form.** Applying N_n x times gives the same formula, with W replaced by a unitary V on C^χ ⊗ (C^d)^{⊗x}. This V is the product of x copies of W that share the χ-dimensional site and each act on their own d-dimensional site. The traces are now over a space of dimension d^x.

**The bound.** Blocks of a unitary are contractions, and so are products of contractions. The trace of a contraction on a space of dimension d^x is at most d^x. So for every x ≥ 1

  |N\_n^x(a)\_{s,t}| ≤ d^x Σ\_{u,v} |a\_{u,v}|.

If N_n(a) = μa with a ≠ 0, this says |μ|^x |a_{s,t}| ≤ C d^x for all x, with C independent of x. Hence |μ| ≤ d.

**The value d is reached.** Summing the formula over s = t uses Σ_s W_{v,s}(W_{u,s})† = δ_{uv} 1 and gives tr N_n(a) = d tr a. So every operator in the range of N_n − d has trace zero. The map N_n − d is then not onto, so it is not one-to-one, and d is an eigenvalue. ∎

**M_n.** The eigenvalues of N_n ⊗ N_n\* are the products of an eigenvalue of N_n and the conjugate of another, so the largest modulus is d².

## Part (ii) for eigenvalues

Remove one factor (λ − d) from the characteristic polynomial of N_n, and let λ_1, …, λ_m be the remaining roots. Put

  r(W) = ∏_{i,j} (λ_i conj(λ_j) − d²).

This is symmetric in the roots, so it is a polynomial in the entries of W and their conjugates. All |λ_i| ≤ d, so r(W) = 0 exactly when some λ_i has modulus d. The unitary group is a connected real-analytic manifold. So either r vanishes identically, or it is non-zero for almost every W. It is enough to find one W with r(W) ≠ 0, that is, one W for which all remaining eigenvalues are smaller than d.

- χ = d: the swap gate. N_n(a) = tr(a) Π has rank one, so its only non-zero eigenvalue is d.
- χ divides d, d = χr: write C^d = C^χ ⊗ C^r and swap the two χ-dimensional factors. Then N_n(a) = r tr(a) Π_χ, again of rank one.
- χ = d^k: write C^χ as k factors of dimension d and let W be a shift register, which puts the d-dimensional site in at one end and takes one out at the other. After k steps everything has been replaced, so the k-th power of N_n has rank one, and N_n has only one non-zero eigenvalue.

So for almost every W, d is a simple eigenvalue of N_n and the others are smaller in modulus. The same then holds for d² and M_n, and subtracting d²|R⟩⟨L|/⟨L|R⟩ removes exactly that eigenvalue. ∎

For other χ the numerics show the same behaviour (for example χ = 3, d = 2), but we have no proof.

## What Lean checks

`DualUnitaryTransfer.lean` (Lean 4.36.0, Mathlib 4.36.0) has no `sorry`, uses only the standard axioms and assumes nothing else. N_n is defined by the partial trace above, and `quadratic_form` links it to the paper's (B18).

- `eigenvalue_bound`: every eigenvalue of N_n has modulus at most d (all unitary W, all χ, d, all n ≥ 1).
- `eigenvalue_card`: d is an eigenvalue of N_n.
- `trace_inequality_false`: (B21) fails for all n ≥ 2 and d ≥ 2.
- `norm_gt`: if N_n(1) ≠ d·1, the largest singular value of N_n is more than d.
- `N_shift`: N_n(Π_χ) = d·Π_χ for every unitary W.
- `N_swap`: N_n(a) = tr(a) Π for the swap gate.
- `M_kron`: M_n, defined on operators on two copies of the n sites, satisfies M_n(a ⊗ a′\*) = N_n(a) ⊗ N_n(a′)\*, so it is N_n ⊗ N_n\*.
- `M_eigenvalue_bound`, `M_eigenvalue_card`: every eigenvalue of M_n has modulus at most d², and d² is an eigenvalue (all unitary W, all χ, d, all n ≥ 1). This is result 2 for M_n.

By hand only: the statements about almost every W (result 3, and the "almost every W" part of result 1).

## Numerical check

`check.py` builds N_n directly from (B18). It confirms the swap gate values. For 354 random W, with n = 2 or 3 and several χ and d, the largest eigenvalue modulus is d, the second is smaller, and the largest singular value is above d.

## Earlier work

We found no earlier proof or counterexample on arXiv, Zenodo (deleted records included) or GitHub (searched on 26 December 2026). We read arXiv version 2, which its authors describe as the journal version.

## Still open

- Part (ii) for eigenvalues for the remaining pairs (χ, d).
- Whether part (ii) with singular values fails for almost every W. It failed for all 80 random W tested with χ = d = 2, and it holds for the swap gate.
