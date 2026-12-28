# Voiculescu's unitaries plus an identity block are never a local minimum of the commutator norm

**AI-assisted proof (Claude)**

**Source.** R. Exel, *The Soft Torus II: A variational analysis of commutator norms*, arXiv funct-an/9212004 (1992); J. Funct. Anal. 126 (1994), 259–273.

**Status.** Conjecture 5.5 is false. Exel's test pair (Ω\_n ⊕ I\_m, S\_n ⊕ I\_m) is not a local minimum for any n ≥ 3, m ≥ 1 (Theorem A), and more generally no irreducible block with scalar commutator λ ≠ ±1 plus a commuting block is a local minimum (Theorem B). Both are proved by hand, by exact second-order computations; numerical checks agree. The case n = 3, m = 1, which already refutes Conjecture 5.5, is also proved completely in Lean 4 with Mathlib (standard axioms only; see the Lean section). Theorem A for all other n and m, and Theorem B, are by hand only. We found no earlier answer (searches listed at the end).

## The question

For unitary matrices u, v, consider the commutator norm ‖uv − vu‖ (operator norm). Write Ω\_n = diag(1, ω, ..., ω^{n−1}) with ω = e^{2πi/n}, and let S\_n be the cyclic shift. These are Voiculescu's unitaries. Their multiplicative commutator Ω\_n S\_n Ω\_n^{-1} S\_n^{-1} is the scalar ω I. Exel proves (Theorem 5.1) that (Ω\_n, S\_n) is a local minimum of the commutator norm on U(n) × U(n). More generally, every irreducible pair whose multiplicative commutator is a scalar other than −I is a local minimum. He also proves the converse for irreducible pairs (Theorem 5.3). For a reducible pair u = ⊕u\_j, v = ⊕v\_j he shows (Theorem 5.4): if (u, v) is a local minimum, then some block of maximal commutator norm has a scalar multiplicative commutator. Then he writes:

> A natural question which one could ask is, of course, whether the converse to Theorem (5.4) is also true. A good test case is given by the pair (Ω\_n ⊕ I\_m, S\_n ⊕ I\_m) [...] Despite strong favorable evidence given by some partial positive results and a large amount of computer simulation supporting this thesis, we were unable to establish a proof for this fact. In fact we do not even know whether the above pair is a local minimum for n = 3 and m = 1. Nevertheless, we conjecture that
> **5.5 Conjecture.** The converse of (5.4) is also true.

## Result

**Theorem A.** For every n ≥ 3 and m ≥ 1, the pair (Ω\_n ⊕ I\_m, S\_n ⊕ I\_m) is not a local minimum of ‖uv − vu‖ on U(n+m) × U(n+m). For n = 3 there are unitaries u\_t → Ω\_3 ⊕ I\_m and v\_t → S\_3 ⊕ I\_m with

  ‖u\_t v\_t − v\_t u\_t‖ = √3 − (1 − 1/(2√3)) t² + O(t³) < √3 = ‖Ω\_3 S\_3 − S\_3 Ω\_3‖.

Since these pairs satisfy the conclusion of Theorem 5.4, Conjecture 5.5 is false.

**Theorem B.** Let (u\_1, v\_1) be an irreducible pair of n × n unitaries with u\_1 v\_1 u\_1^{-1} v\_1^{-1} = λI, λ ≠ ±1 (so n ≥ 3), and let (u\_2, v\_2) be any pair of commuting m × m unitaries, m ≥ 1. Then (u\_1 ⊕ u\_2, v\_1 ⊕ v\_2) is not a local minimum.

So, among pairs made of one Exel-type block and a commuting part, Theorem 5.4's necessary condition is never sufficient.

(The literal statement of 5.5 also fails for a trivial reason. The irreducible pair (Ω\_2, S\_2) has multiplicative commutator −I, and it is not a local minimum: by Exel's Lemma 5.2 the commutator map is a submersion there, so nearby commutators have eigenvalues e^{±iθ} with θ < π. Exel excludes −I in Theorem 5.1, so the theorem above is the substantive answer.)

## Proof of Theorem A for n = 3

It suffices to take m = 1: for larger m, leave the remaining identity block untouched. Its multiplicative commutator stays 1, which contributes 0 to the norm. Let E = ℂ³ (the Voiculescu block) and F = ℂ (the identity block). Set u\_0 = Ω\_3 ⊕ 1 and v\_0 = S\_3 ⊕ 1, so that γ\_0 := u\_0 v\_0 u\_0^{-1} v\_0^{-1} = ωI\_E ⊕ 1 with ω = e^{2πi/3}.

**Norm via the multiplicative commutator.** For unitaries, uv − vu = (γ − I)vu with γ = uvu^{-1}v^{-1}, so ‖uv − vu‖ = ‖γ − I‖ = max |e^{iθ} − 1| over the eigenvalues e^{iθ} of γ. Hence ‖uv − vu‖ < √3 if and only if every eigenvalue has cos θ > −1/2, that is, if and only if the Hermitian matrix X := γ + γ\* + I is positive definite. At the base point X\_0 = 0\_E ⊕ 3.

**The path.** Let u\_t = u\_0 exp(i(tA + t²D)) and v\_t = v\_0 exp(i(tB + t²E')). Here A and B are Hermitian and off-diagonal (they couple E with F only), and D, E' are Hermitian and supported on E × E. Expand X(t) = X\_0 + tX\_1 + t²X\_2 + O(t³).

* X\_1 has zero E×E block: the first-order change of γ in the E×E block comes only from the E×E parts of the generators, and those are O(t²).
* So the Schur complement of the F×F entry is
  S(t) = X\_EE − X\_EF X\_FF^{-1} X\_FE = t² (X\_2,EE − X\_1,EF X\_1,FE / 3) + O(t³) = t² (Y + i√3 Z) + O(t³).
  Here Y is the value for D = E' = 0. The term i√3 Z comes from D, E': by Exel's formula dγ(uh, vk) = uv(v^{-1}hv − h + k − u^{-1}ku)u^{-1}v^{-1}, the order-t² block perturbation changes γ\_EE by ω·Z. Here Z ranges over all of su(3), because (Ω\_3, S\_3) is irreducible (Exel's Lemma 5.2: the map is onto su(n)). It changes X\_EE by ωZ + (ωZ)\* = (ω − ω̄)Z = i√3 Z, so D, E' can add **any traceless Hermitian matrix** to Y.
* Hence, if tr Y > 0, choose D, E' with i√3 Z = (tr Y/3) I − Y. Then S(t) = t² (tr Y / 3) I + O(t³) is positive definite for all small t ≠ 0, and X\_FF(t) = 3 + O(t) > 0. So X(t) is positive definite, and ‖u\_t v\_t − v\_t u\_t‖ < √3.

**The trace of Y (by hand).** Write the skew-Hermitian generators iA and iB as [[0, α], [−α\*, 0]] and [[0, β], [−β\*, 0]] with α, β ∈ ℂ³. Moving the conjugations to one side gives γ = γ\_0 · e^{tW\_1} e^{tW\_2} e^{−tW\_3} e^{−tW\_4}. Each W\_k is off-diagonal with E–F column x\_k, where x\_1 = S Ω S^{-1} α, x\_2 = S Ω β, x\_3 = S Ω α and x\_4 = S β (S = S\_3, Ω = Ω\_3). Expanding to second order, and using |ω − 1|² = 3 = X\_0,FF:

  tr Y = 2 Re(ω · tr G) − |y|², where y = x\_1 + x\_2 − x\_3 − x\_4 and
  tr G = −½ Σ\_k |x\_k|² − (x\_2\*x\_1 − x\_3\*x\_1 − x\_4\*x\_1 − x\_3\*x\_2 − x\_4\*x\_2 + x\_4\*x\_3).

Take A = off(i·f) and B = off(f) with f = (1, 1, 1), so α = −f and β = i f. With φ = Ω f = (1, ω, ω²) we have S f = f and Sφ = ω²φ, so x\_1 = x\_3 = −ω²φ, x\_2 = iω²φ and x\_4 = i f. Since f\*φ = 1 + ω + ω² = 0:
|y|² = |iω²φ − if|² = 6, Σ|x\_k|² = 12, x\_2\*x\_1 = 3i, x\_3\*x\_1 = 3, x\_3\*x\_2 = −3i, and x\_4\*x\_1 = x\_4\*x\_2 = x\_4\*x\_3 = 0. So tr G = −6 − (6i − 3) = −3 − 6i, and

  tr Y = 2 Re((−½ + i√3/2)(−3 − 6i)) − 6 = (3 + 6√3) − 6 = 6√3 − 3 > 0.

Then S(t) = t²(2√3 − 1)I + O(t³). On the E block 2cos θ + 1 = (2√3 − 1)t² + O(t³), so θ = 2π/3 − (2√3 − 1)t²/√3 + O(t³), and ‖γ − I‖ = 2 sin(θ/2) = √3 − (1 − 1/(2√3))t² + O(t³). ∎

**Why the computer evidence pointed the other way (n = 3).** With off-diagonal perturbations alone (D = E' = 0), Y is not positive definite: for the f-direction its eigenvalues are 9.70, 0, −2.30. Numerically, no off-diagonal direction lowers the norm at second order: the best second-order coefficient is exactly 0. The decrease appears only when the order-t² block correction rebalances the three angles inside the E block. Generic random perturbations of size t carry block parts of size t, not t², so they miss it.

## Checks

* `check.py` evaluates the path numerically, with D, E' solved from the linear system. The ratio (‖u\_t v\_t − v\_t u\_t‖ − √3)/t² tends to −0.71132 (t = 10^{-3}), matching −(1 − 1/(2√3)) = −0.71132. It also recomputes tr Y = 7.39230 = 6√3 − 3.
* The trace formula and Y were also computed with exact symbolic arithmetic (sympy). This gave tr Y = 6√3 − 3, and Y has the eigenvalues listed above.

## Proof of Theorem A for every n ≥ 3

The proof for n = 3 above carries over word for word, with ω = e^{iθ}, θ = 2π/n. The threshold is now ‖γ − I‖ < |ω − 1|, that is, X := γ + γ\* − 2cos θ · I ≻ 0, and X\_0 = 0\_E ⊕ |ω − 1|². The block correction changes X\_EE by ωZ + (ωZ)\* = 2i sin θ · Z, which is again any traceless Hermitian matrix because sin θ ≠ 0. Only the trace of Y changes. With φ = Ω\_n f we still have f\*φ = 0, |f|² = |φ|² = n, Sf = f and Sφ = ω̄φ. Take α = a f and β = b f. Then x\_1 = x\_3 = aω̄φ, x\_2 = bω̄φ, x\_4 = b f, so

  |y|² = |bω̄φ − b f|² = 2n|b|², Σ|x\_k|² = 2n(|a|² + |b|²), x\_2\*x\_1 = n b̄a, x\_3\*x\_1 = n|a|², x\_3\*x\_2 = n ā b, x\_4\*x\_k = 0,

  tr G = −n|b|² − 2in Im(b̄a), and

  **tr Y = 4n sin θ · Im(b̄a) − 2n(1 + cos θ)|b|².**

There is no |a|² term. With b = 1 and a = i·cot(θ/2) this gives tr Y = 4n cos²(θ/2) > 0. (At n = 3, a = −1, b = i it is 6√3 − 3, as above.) ∎

## Proof of Theorem B

*Spectra.* From uv = λvu, if v\_1ψ = σψ then v\_1(u\_1ψ) = λ̄σ u\_1ψ. Let d be the order of λ. Then u\_1^d commutes with v\_1 (and with u\_1), so it is a scalar by irreducibility; the span of ψ, u\_1ψ, ..., u\_1^{d−1}ψ is invariant, hence everything. So n = d, λ = e^{iθ} with θ = 2πk/n, gcd(k, n) = 1, and v\_1 has the n simple eigenvalues σλ̄^j: a coset of the n-th roots of unity. The same holds for u\_1.

*Reduction to one line.* The commuting pair (u\_2, v\_2) has a common unit eigenvector e, u\_2 e = z e, v\_2 e = w e. Only E = ℂ^n and the line L = ℂe are perturbed; the rest of the second block keeps commutator 1, where X = 2 − 2cos θ > 0.

*Perturbing u only.* Take a unit eigenvector ψ of v\_1, v\_1ψ = σψ, and P = a ψe\* − ā eψ\* (skew-Hermitian, coupling E and L). Put u\_t = u\_0 e^{tP}, v\_t = v\_0 (plus the order-t² block corrections of the n = 3 proof). Then γ\_t = u\_0 e^{tP} e^{−tQ} u\_0^{-1} γ\_0 with Q = v\_0 P v\_0^{-1} = μ a ψe\* − conj(μa) eψ\*, μ := σ w̄ = e^{iν}. As u\_0 commutes with γ\_0 = λI\_E ⊕ 1, X\_t is unitarily equivalent (by a block-diagonal unitary) to the X of M\_t = e^{tP}e^{−tQ}γ\_0. Expanding,

  M\_t = γ\_0 + t(P − Q)γ\_0 + t²(P²/2 + Q²/2 − PQ)γ\_0 + O(t³).

The E×E block of the t² term is λ(μ̄ − 1)|a|²ψψ\*, and the first-order E–L entry of X is (1 − μ)(1 − λ̄)aψ. With X\_0,LL = |1 − λ|²,

  tr Y = 2Re(λ(μ̄ − 1))|a|² − |1 − μ|²|a|² = 4|a|² cos(θ/2) [cos(ν − θ/2) − cos(θ/2)].

For θ < π this is positive exactly when ν ∈ (0, θ) mod 2π; for θ > π exactly when ν ∈ (θ, 2π). As σ runs over the spectrum of v\_1, ν runs over a coset of the n-th roots of unity (spacing 2π/n), and the interval has length 2πk/n or 2π(n − k)/n. Whenever tr Y > 0, the n = 3 Schur-complement argument (block corrections D, E′ on E making S(t) scalar, possible since sin θ ≠ 0) finishes the proof. A good σ exists unless that length is 2π/n and the coset contains the endpoints, that is, unless θ ∈ {2π/n, 2π − 2π/n} and w ∈ spec(v\_1).

*Perturbing v only.* Swapping u and v replaces γ by vuv^{-1}u^{-1} = γ^{-1}, with the same norm. So the same argument, with an eigenvector of u\_1, works unless z ∈ spec(u\_1).

*The remaining case.* θ ∈ {2π/n, 2π − 2π/n}, z ∈ spec(u\_1), w ∈ spec(v\_1). Multiplying u by z̄ and v by w̄ changes neither commutator, so we may take z = w = 1 and 1 ∈ spec(u\_1) ∩ spec(v\_1). Take v\_1ψ\_0 = ψ\_0 and ψ\_j = u\_1^jψ\_0. Then u\_1^n is a scalar with eigenvalue 1, so u\_1^n = I; in the orthonormal basis ψ\_0, ..., ψ\_{n−1}, u\_1 is the cyclic shift and v\_1 = diag(λ̄^j). After swapping u and v, and taking complex conjugates if λ = ω̄ (both preserve norms and local minima), the pair is (Ω\_n ⊕ 1, S\_n ⊕ 1), which is Theorem A. ∎

## Numerical checks for every n

* The trace formula in Theorem A agrees with the exact quadratic form (`general_n.py`) for random a, b and n = 3, 4, 5, 7, 12, 30. The full path with D, E′ solved numerically lowers the norm at second order for n = 3, 4, 5, 7, 12.
* `check_general.py` runs the u-only path of Theorem B, with D, E′ solved, for (n, k) = (3,1), (4,1), (5,2), (7,3), (5,1) and various z, w: tr Y matches 4cos(θ/2)[cos(ν − θ/2) − cos(θ/2)] (|a| = 1), and (‖u\_tv\_t − v\_tu\_t‖ − |λ − 1|)/t² matches the predicted −tr Y/(4n sin(θ/2)).
* Not proved: a second block that does not commute. In random tests (n = 3, 4, 5, 6, second block 2 × 2 with smaller commutator norm, including commutator angles up to 0.99θ) the second-order form always had a positive direction, so we expect Theorem B to hold for any second block with smaller commutator norm. A rank-one coupling along one eigenvector, as above, is not always enough there.

## Lean proof (n = 3, m = 1)

`lean/` is a Lake package (Lean 4.36.0, Mathlib v4.36.0, 554 lines; clean build about 90 s after Mathlib). The main theorem, in `Exel/Main.lean`:

```lean
theorem exel_conjecture_5_5_false :
    ¬ IsLocalMin
      (fun p : unitary (Matrix (Fin 4) (Fin 4) ℂ) × unitary (Matrix (Fin 4) (Fin 4) ℂ) =>
        l2norm ((p.1 : Matrix (Fin 4) (Fin 4) ℂ) * p.2 - p.2 * p.1))
      (⟨Ω₃I, Ω₃I_mem⟩, ⟨S₃I, S₃I_mem⟩)
```

Here Ω₃I = diag(1, e^{2πi/3}, e^{4πi/3}, 1), S₃I is the cyclic shift e₀ ↦ e₁ ↦ e₂ ↦ e₀ plus a fixed e₃, l2norm is Mathlib's operator (spectral) norm on matrices, and the topology is the usual one on the unitary group. `#print axioms` gives propext, Classical.choice, Quot.sound only. Nothing is assumed.

The Lean proof does not use exp or a general perturbation theory. It uses an exact rational path, in the basis where Ω₃ is diagonal (the Fourier-dual form of the f-direction):

* u\_r = Ω₃I · R(θ) · diag(p̄, p, 1, 1) and v\_r = S₃I · R′(2θ). R(θ) is the real rotation by θ = 2 arctan r in the (e₀, e₃) plane. R′ is the rotation [[cos, i sin], [i sin, cos]] in the same plane. p = (1 + ir²)/(1 − ir²). All entries are rational in r, √3 and i, and unitarity is checked entry by entry (`Exel/Unitary.lean`).
* X = γ + γ\* + I with γ = u\_r v\_r (v\_r u\_r)\*. All 16 entries are computed exactly (`Exel/Entries.lean`). Then D X D, with D = diag(1/r, 1/r, 1/r, 1), is an explicit matrix Q(r), continuous in r.
* Q(0) = [[2+2√3, 4, 0, −3−√3i], [4, 2+12√3, 0, −3+√3i], [0, 0, 2√3, 0], [−3+√3i, −3−√3i, 0, 3]]. An explicit completion of squares shows z\*Q(0)z ≥ |z|²/10 (`Exel/Limit.lean`). Continuity then gives z\*Q(r)z ≥ |z|²/20 for small r, hence w\*Xw ≥ (r²/20)|w|² (`Exel/Perturb.lean`).
* The identity M\*M + W\*XW = 3, with M = uv − vu and W = vu, gives ‖M y‖² ≤ (3 − r²/20)‖y‖², so ‖u\_r v\_r − v\_r u\_r‖ ≤ √(3 − r²/20) < √3 ≤ ‖Ω₃I S₃I − S₃I Ω₃I‖ (`Exel/Norm.lean`, `Exel/Main.lean`).

Theorem A for the other values of n and m, and Theorem B, are not in Lean.

## Earlier work and searches

The source used is the arXiv version, funct-an/9212004; the 1994 journal version was not read. OpenAlex lists 17 works citing the JFA paper. Three of them were searched in full text: Eilers–Exel, math/9810165; Enders–Shulman, 2403.12224; and the Li–Caudrelier preprint. The other 14 were judged by title and abstract. Eilers–Loring, "Computing contingencies for stable relations" (1999), is the closest in topic and could not be read. About 15 related papers on almost commuting unitaries, by Hastings, Loring, Vides, Osborne and others, do not treat local minima of the commutator norm. None of these works settles Conjecture 5.5. GitHub issue, README and code searches ("soft torus", Exel commutator, Voiculescu unitaries local minimum, the arXiv id), DataCite and Zenodo records, and several large collections of AI-written results found nothing.
