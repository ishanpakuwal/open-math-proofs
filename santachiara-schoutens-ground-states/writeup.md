# Zero-energy ground states of the Santachiara–Schoutens N = 4 supersymmetric chain exist for every even length

**AI-assisted proof (Claude)**

## The problem

R. Santachiara and K. Schoutens, *Supersymmetric model of spin-1/2 fermions on a chain*, arXiv:cond-mat/0503354 (J. Phys. A 38, 2005), build an N = 4 (SU(2)-extended) supersymmetric model of spin-1/2 fermions on a periodic chain of L sites. Fermions form clusters separated by empty sites; a cluster of 2k fermions is a spin singlet and a cluster of 2k+1 fermions is a spin doublet (label up or down). The supercharges Q̄↑, Q̄↓ add a fermion at an empty site and merge the neighbouring clusters with amplitudes given in their Eqs. (8), (15) and Fig. 5.

Section 2.4 reports zero-energy (supersymmetric) ground states for L = 4, 6, 8 and, from numerics, for L = 10, 12, 14 in the sectors (N↑, N↓) = (3,3), (4,4), (5,5), and none for odd L up to 13. They write: "At present, we do not have a good grasp of the pattern for the existence of supersymmetric ground states for general L. The quick arguments based on the Witten index ... do not apply ... From our explicit results up to L = 14, there is an obvious conjecture that supersymmetric ground states exist for general even L." The conclusion repeats that this is open.

## Result

**Theorem 1.** For every even L ≥ 4 the model has a zero-energy state in the sector (N↑, N↓) = (L/2 − 1, L/2 − 1), that is, with exactly two empty sites.

**Theorem 2.** For every even L ≥ 6 the model also has a zero-energy state in the sector (N↑, N↓) = (L/2 − 2, L/2 − 2), with exactly four empty sites. These are the sectors the paper reports: (3,3), (4,4), (5,5) at L = 10, 12, 14.

These are mathematical statements about the paper's lattice model (not claims about any material). Either theorem settles the conjecture as stated, and Theorem 2 proves it in the paper's own family of sectors. Numerically (L = 4 to 14) each of the two sectors contains exactly one supersymmetric state, and for L ≤ 12 no balanced sector with six or more empty sites has any.

Note on the paper's data: the paper names one sector per length. Our reconstruction has a zero mode in every sector it names and reproduces its explicit L = 6 state, Eq. (18) (coefficients 4 : 3 : 1). It also has the two-hole state at every even L; see the section on fidelity below for its translation label.

## Proof of Theorem 1 (two holes)

**Step 1. Zero modes are cohomology.** By the paper's algebra (2), {Q↑, Q̄↑} = H + J⁰, with Q↑ the adjoint of Q̄↑ for the paper's inner product (norms (14)). On a sector with N↑ = N↓ we have J⁰ = 0, so H ψ = 0 there exactly when ψ is harmonic for Q̄↑. So a zero-energy state exists in sector (n, n) as soon as Q̄↑ has nonzero cohomology there. That cohomology does not depend on the inner product or on rescaling basis vectors.

**Step 2. The paper's charge is the plain merge operator.** Write d(C) for the number of down spins in a cluster C. The unnormalised amplitudes of Q̄↑ (paper, before Eq. (12)) are binomial coefficients, and each one equals w(E)/(w(C₁)w(C₂)) with w(C) = d(C)!, where C₁, C₂ are the merged clusters and E the result. For example y = C(n, m) = n!/(m!(n−m)!) for merging a 2m- and a 2(n−m)-cluster, and t = C(n+1, m) for merging two down doublets. So after rescaling every cluster state by d(C)! all magnitudes are 1.

Signs: with the standard Jordan–Wigner sign (−1)^(number of fermions to the left) and clusters ordered by their first site, the signs as we read them from the PDF are not nilpotent. Flipping the sign of the t, z, z' families and multiplying the y, x families on the odd side by (−1)ⁿ makes them nilpotent (checked on rings up to L = 9). Every nilpotent sign choice we found is then equivalent to all signs +1. We checked this by solving the sign equations exactly for clusters up to 9 sites. The equivalence is the diagonal rescaling |C⟩ ↦ (−1)^(d(d−1)/2 + start(C)·d)|C⟩, which is well defined on a ring of even length. We checked by hand that it matches each of the six amplitude families, and by computer on rings up to L = 10.

So, up to a diagonal change of basis, Q̄↑ is the following operator Q. A cluster has a charge q = N↑ − N↓ ∈ {−1, 0, 1} with q ≡ size (mod 2). Q adds an up fermion at an empty site with sign (−1)^(fermions before it), merging the clusters on both sides (an empty side counts as a cluster of size 0 and charge 0). The term is kept when the merged charge q₁ + q₂ + 1 lies in {−1, 0, 1}, and dropped otherwise.

**Step 3. Notation.** Cut the ring after each empty site. A state with h holes becomes h \*blocks\*: cluster plus the hole that follows it, with length a = size + 1 and charge q. T is the fermionic translation (Q T = T Q). A state with a hole at site L − 1 is \*based\*. We write it as [(a₁,q₁) | (a₂,q₂) | …], with the first block starting at site 0.

**Step 4. The cocycle.** Let ψ be the vector on two-hole states with ψ(T^r s) σ = (−1)^r ψ(s) (σ the fermion sign of T^r), ψ[(1,0) | (L−1,0)] = 1, and zero off the orbit of single-cluster states. The orbit has L states. The relation is consistent because T^L acts as +1 on states with an even number of fermions. It forces ψ[(L−1,0) | (1,0)] = −1. The based one-hole state receives exactly two terms, from filling site 0 of [(1,0) | (L−1,0)] and from filling site L−2 of [(L−1,0) | (1,0)], both with sign +1. So (Qψ) = 1 − 1 = 0 there, and by covariance Qψ = 0.

**Step 5. The dual functional.** Define Φ on two-hole states by the same covariance and, on based states [(a₁,q₁) | (a₂,q₂)] (where q₂ = −q₁ and a₁ + a₂ = L):

- Φ = a₁ − a₂ if q₁ = 0,
- Φ = 2a₂ if q₁ = +1,
- Φ = −2a₁ if q₁ = −1.

Each orbit has two based representatives, related by T^(a₂) with sign (−1)^(a₂ + s₁s₂). The formula satisfies that relation in all three cases, so Φ is well defined.

Φ ∘ Q = 0 on three-hole states of charge −1. By covariance it is enough to take a based state [(a₁,q₁) | (a₂,q₂) | (a₃,q₃)] with s\_i = a\_i − 1. Q fills each of the three holes, and all three merges are allowed when q₁ + q₂ + q₃ = −1. Filling the holes after blocks 1 and 2 gives based states with signs (−1)^(s₁) and (−1)^(s₁+s₂). Filling site L−1 gives a wrapped cluster. Rotating it back to a based state contributes a total sign (−1)^(s₃(s₁+s₂)+1) = −1, because s₁ + s₂ + s₃ = L − 3 is odd. So we need

(−1)^(s₁) Φ[(a₁+a₂, q₁+q₂+1) | (a₃,q₃)] + (−1)^(s₁+s₂) Φ[(a₁,q₁) | (a₂+a₃, q₂+q₃+1)] − Φ[(a₃+a₁, q₃+q₁+1) | (a₂,q₂)] = 0.

The charge triple is a rotation of (−1, 0, 0) or of (−1, −1, 1), and the parities s\_i ≡ q\_i fix the signs. For example, for (q₁,q₂,q₃) = (−1,0,0) the left side is −(a₁+a₂−a₃) + 2a₁ − (a₃+a₁−a₂) = 0, and for (1,−1,−1) it is −2a₃ + 2(a₂+a₃) − 2a₂ = 0. The other four cases are just as short (written out in proof-notes.md).

**Step 6. Pairing.** Φ and ψ have the same translation behaviour, so Φ(s)ψ(s) is constant on the orbit of single-cluster states, and

Φ(ψ) = L · Φ[(1,0) | (L−1,0)] = L(1 − (L−1)) = −L(L−2) ≠ 0.

If ψ were Q of something, Φ(ψ) would be 0. So ψ is a nonzero cohomology class in sector (L/2−1, L/2−1), and by Step 1 a zero-energy state exists there. ∎


## Proof of Theorem 2 (four holes)

Steps 1 to 3 are as above. We use the hole-list convention of the Lean file: a state is its list of holes p₀ < p₁ < … (positions 0 to L−1) with the charge q\_k of the cluster that follows hole k cyclically, and filling hole r has sign (−1)^(p\_r + r).

**The cocycle.** Let ψ₄ be the sum, over the L translates, of two kinds of states:

- A: four adjacent empty sites followed by one singlet cluster of L − 4 fermions;
- B: two empty sites, one up fermion, two empty sites, then a down doublet of L − 5 fermions.

Each state gets coefficient (−1)^r, where r is the index (in the sorted hole list) of the hole followed by the long cluster. The same rule gives the two-hole cocycle ψ of Step 4.

ψ₄ is closed. Write A\_i, B\_i for the states whose first hole is at site i. Filling the four holes of A\_i gives four three-hole states, and filling the holes of B\_i gives two (the other two fillings would make a cluster of charge 2). They cancel in pairs: the state reached by filling the first hole of A\_i is the one reached by filling the last hole of A\_{i+1}; filling the third hole of A\_i and the last hole of B\_i give the same state; filling the second hole of A\_i and the first hole of B\_{i−1} give the same state. With the signs above each pair cancels. For the states that do not wrap around site 0 this is a telescoping sum, and the seven wrapped states cancel the boundary terms.

**The dual functional.** Define Φ₄ on four-hole states by its charges alone:

- Φ₄ = 1 if all four charges are 0;
- Φ₄ = −2 if the charges, in hole order, are (+1, 0, 0, −1);
- Φ₄ = 0 otherwise.

Φ₄ ∘ Q = 0 on every five-hole state. A filling changes the charge list by merging two neighbours into q + q' + 1. A five-hole state can reach the support of Φ₄ only if its charges are a single −1 with all others 0, or (+1 at hole 0, −1 at hole j, −1 at hole 4) for some j between 1 and 3, or (−1, +1, 0, 0, −1). For a single −1 not at the last hole, the two fillings next to it reach all-zero states with opposite signs, because the −1 cluster has odd length. For a single −1 at the last hole, three fillings contribute: two reach the all-zero state with sign (−1)^(p₀) each, and one reaches (+1, 0, 0, −1) with sign (−1)^(p₀) and weight −2, so they sum to 0. In the second case the two fillings next to hole j reach the (+1, 0, 0, −1) state with opposite signs. In the third case the fillings of holes 0 and 1 both reach (+1, 0, 0, −1), again with opposite signs. The parities used are the cluster parities (length ≡ charge mod 2). In Lean this step is a 243-case check over the charges, proved by `decide`.

**Pairing.** Only the A states meet the support of Φ₄: L − 3 of them have coefficient −1 and the three wrapped ones have +1, −1, +1. So Φ₄(ψ₄) = −(L − 4) ≠ 0 for L ≥ 6, and ψ₄ is a nonzero class. ∎

The same idea gives a simpler dual functional for Theorem 1: Φ₂ = 1 on (0, 0), −2 on (+1, −1), 0 otherwise, with Φ₂(ψ) = −(L − 2). The Lean file uses the linear Φ of Step 5 for Theorem 1.

## Is the reconstructed operator the paper's model?

Sign corrections, listed openly. Reading the paper's sign formulas for Q̄↑ (the display after Eq. (11)) with the standard Jordan–Wigner sign gives an operator that is not nilpotent. Nilpotency is restored by these changes: t̄ and z̄, z̄' get an overall factor −1, and ȳ, x̄(2n,2m+1) get a factor (−1)ⁿ. Magnitudes are unchanged. We call this choice X1 (`scripts/x1.py`). Q̄↓ is then built from Q̄↑ with the paper's rules (11), unchanged.

Checks of the whole model with these signs. Adjoints are taken with the norms (14), on rings up to L = 8 (`scripts/alg.py`):

- Q̄↑² = Q̄↓² = {Q̄↑, Q̄↓} = 0.
- {Q↑, Q̄↑} − {Q↓, Q̄↓} = −(N↑ − N↓) exactly, so both diagonal relations of (2) give the same H, and [H, Q̄α] = Q̄α in the paper's energy units (E = 2·{Q↑,Q̄↑} + (N↑ − N↓)).
- {Q↓, Q̄↑} acts as J⁺ on doublets, with sign (−1)^(n+1) on a (2n+1)-doublet. That is a sign convention for the down doublets (a diagonal ±1 change of basis), and J⁻ is its transpose.
- Fig. 9 (L = 4): every energy and every translation label is reproduced (E = 0, 1, 2, 4, 5, 6, 7, 8, 9, 10).
- The E = 0 state (17) at L = 4: all relative signs agree. The magnitude ratio of the ↑◦↓ terms to the singlet terms is 2 : 1 in our model, against 1 : 1 as printed. Normalisation cannot explain this: by (14) the norms of a one-site cluster and of a two-site singlet are both 1, so the normalised and unnormalised ratios agree, and the zero mode in that sector is unique.
- Fig. 10 (L = 6, t = 1): the multiplets at E = 12, 13, 14, the one starting at E = 4, and the E = 0 singlets are reproduced. Two labels (E = 9 at (1,1), E = 7 at (2,0)) do not occur in our spectrum. The (2,0) sector is the fully polarised M1 model (as the paper says), and an independent M1 computation (`scripts/m1.py`) has no E = 7 there either, so we read these as label slips in the figure.
- Fig. 10 shows an E = 0 singlet in sector (2,2) at L = 6. That is the two-hole state of our theorem. The text names the (1,1) state, Eq. (18), which our model also has.

Translation labels, in the only convention we found that reproduces Fig. 9 and (17): the two-hole zero mode has t = (−1)^(L/2) (L = 4 to 12), and the four-hole one has t = (−1)^(L/2+1) (L = 6 to 12). So the two-hole state exists at every even L and, for L ≡ 2 (mod 4), it lies in a different translation sector from the t = 1 states the paper discusses. The paper's L = 6 figure appears to show it (the E = 0 singlet drawn at (2,2)). At L = 8 the labels in this convention (four-hole t = −1, two-hole t = +1) do not match the paper's wording ("unique ground state in (2,2) with t = 1"); we note this without drawing a conclusion, since the paper's translation convention is not spelled out.

## Checks

- Hilbert-space dimensions agree with the paper's Fig. 2 (L = 2 to 6).
- The harmonic state at L = 6, sector (1,1), has the paper's coefficients 4 : 3 : 1 (Eq. (18)).
- Cohomology of Q in sectors (n, n): exactly one class for two holes and for four holes, L = 4 to 14. None appears on the diagonal for odd L = 5, 7, 9, as in the paper.
- `scripts/verify.py` checks, for L = 4 to 16, that Qψ = 0, Φ ∘ Q = 0 on every three-hole state, and Φ(ψ) = −L(L−2). For L ≤ 10 it also checks the diagonal equivalence of Step 2.

## What Lean covers

File: `SantachiaraSchoutens.lean` (1,486 lines, Lean 4 with Mathlib). It compiles with no `sorry`, and all four main theorems use only the standard axioms (propext, Classical.choice, Quot.sound).

Set-up in Lean. A basis state is the list of its holes in increasing order, each with the charge q ∈ {−1, 0, 1} of the cluster that follows it (cyclically). `valid L s` says the positions are increasing and below L, the charges are in {−1, 0, 1}, and each cluster's size has the parity of its charge. The charge `Q L amp` fills a hole with an up fermion, with sign (−1)^(position + index of the hole) (the number of fermions before it) and amplitude `amp(size₁, q₁, size₂, q₂)` of the two merged clusters. Two amplitude functions are defined:

- `amp1`: 1 when the merged charge is in {−1, 0, 1}, else 0 (the plain operator of Step 2).
- `paperAmp`: the paper's six binomial families t, y, z, z', x(2n,2m), x(2n,2m+1) for Q̄↑, with the X1 sign repairs listed above, and 0 for a forbidden merge.

What Lean proves:

- `SS.main_plain` (Theorem 1, every even L ≥ 4): ψ is a nonzero combination of valid two-hole states, Q ψ = 0 for the plain operator, and ψ ≠ Q x for every combination x of valid states (any number of holes). Proof as in Steps 4 to 6: `Q_psi`, `Phi_psi` (Φ(ψ) = −L(L−2)), `Phi_Q_single` (Φ ∘ Q = 0 on every valid state).
- `SS.main_paper` (Theorem 1 for the paper's amplitudes): the same statements for `paperAmp`, with the vector G ψ, where G multiplies each basis state by W(s) = Π over clusters of d! · (−1)^(C(d,2) + start·d) (d = number of down spins, start = first site of the cluster).
- `SS.main_plain4` and `SS.main_paper4` (Theorem 2, every even L ≥ 6): the same four statements for ψ₄ (`psi4`) and G ψ₄, with Φ₄ (`Phi4`): `Q_psi4`, `Phi4_psi4` (Φ₄(ψ₄) = −(L−4)), `Phi4_Q_single` (via the charge check `chargeZ`).
- The change of basis is proved, not assumed: `paperAmp_eq` gives the closed form of all six families, `gauge_merge` proves paperAmp · w(C₁) w(C₂) = amp1 · w(E) for each single merge, and `coef_rel_two`, `coef_rel_three`, `coef_rel_four`, `coef_rel_five` turn it into the matrix identity on states with two to five holes, including the merge across the end of the ring (this is where L even is used).

What stays by hand:

- Step 1, from nonzero cohomology to a zero-energy state. It uses the paper's algebra (2) and its inner product, which are not in Lean.
- That the Lean sign convention (fermions counted from site 0 up to the hole) gives the same operator as our Python model up to a diagonal ±1 change of basis (checked by computer for L = 4 to 9, `scripts/kap.py` with `scripts/qs.py`).
- The X1 sign repairs themselves. They are our reading of the paper, supported by the algebra and figure checks above; Lean takes `paperAmp` as a definition.

## Earlier claims

None found: GitHub issues, repository READMEs and code (arXiv id, authors, topic words), an index of AI-written preprints, DataCite, the five works citing the paper (three read in full text, all citing it in passing), and the later papers of both authors on lattice supersymmetry. arXiv has v1 and v2, a day apart, with no erratum.

## Scripts

`scripts/m.py` (cluster model, charge Q̄↑), `x1.py` (nilpotent signs), `hs.py` (sector cohomology), `verify.py` (proof checks), `lst.py` (a Python mirror of the Lean definitions, checks Qψ = 0 and Φ(ψ) = −L(L−2) for L = 4 to 20), `chk2.py` (nilpotency of both Lean amplitude functions and the change of basis on the Lean state lists), `psi4gen.py` (the four-hole cocycle: Qψ₄ = 0 and Φ₄(ψ₄) = −(L−4) for L = 6 to 30), `const.py` (Φ₄ ∘ Q = 0, also the analogous functionals for 2 and 6 holes), `allh.py` (cohomology for every even number of holes, L ≤ 12), plus helpers.
