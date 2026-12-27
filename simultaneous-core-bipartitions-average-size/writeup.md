# The average size of simultaneous core bipartitions (Fayers' Conjectures 4.6 and 4.7)

**AI-assisted proof (Claude)**

## The question

M. Fayers, *Simultaneous core multipartitions*, European J. Combin. 76 (2019); arXiv:1709.00079 (v2, July 2018), Section 4. Fayers defines core bipartitions C(s | c, d) as a generalisation of s-cores of partitions. He counts the finite sets of simultaneous core bipartitions, and he proposes formulas for their average size, extending Armstrong's conjecture on the average size of simultaneous (p, q)-cores.

- **Conjecture 4.6.** Let 0 ≤ a, b < s with gcd(s, a − b) = 1. Then the average of |λ| + |μ| over (λ, μ) ∈ C(s | 0,a) ∩ C(s | 0,b) is
  (s + 1)(a(s − a) + b(s − b) + 1 − s)/12.
- **Conjecture 4.7.** Let 0 ≤ a < s and b ≥ 0 with gcd(s, a − b) = 1. Then the average of |λ| + |μ| over (λ, μ) ∈ C(s | 0,a) ∩ C(0 | 0,b) is
  ((s + 1)a(s − a) + (s − 1)(b − 1)(b + s + 1))/12.

Fayers notes that the case a = 0 of each conjecture contains Armstrong's conjecture, which Johnson (2018) and Wang (2016) proved.

## Result

**Theorem.** Both conjectures are true, for every choice of s, a and b allowed in them.

The proof gives one formula for both. Let κ_U = a(s − a)/(s − 1). Let κ_V = b(s − b)/(s − 1) in the setting of 4.6, and κ_V = b(b + s)/(s + 1) in the setting of 4.7. Then the average size is

  **(s² − 1)(κ_U + κ_V − 1)/12.**

Substituting the two values of κ_V gives exactly the two conjectured formulas.

**Remark (more general, computed but not written out in full).** The same argument applies to C(s | 0,a) ∩ C(t | 0,b) whenever s divides t and gcd(s, a − b) = 1. These are the bicores Fayers counts in his Theorem 4.2. Here the second vector v ranges over compositions of b into s parts of size at most t/s, and κ_V = s²·Var(v_0)/(s − 1) for v uniform. `checks/gen.py` compares this formula with a brute-force enumeration from the definitions for (s, t) = (2,4), (2,6), (3,6), (3,9), (4,8). All 50 cases whose enumeration is complete agree in count and average. The other 6 cases also agree, but the enumeration up to total size 14 may have missed bicores there (output in `checks/gen_out.txt`). Only Conjectures 4.6 and 4.7 are claimed as proved here. Conjecture 4.8 (s and t coprime, a = b) needs a different parametrisation and is proved in [simultaneous-core-bipartitions-coprime](../simultaneous-core-bipartitions-coprime/writeup.md).

**Corollary (known).** Take a = 0, b = p and s = p + q with gcd(p, q) = 1, in 4.6. Fayers' remark identifies the bicores with the pairs (λ, λ), where λ is a (p, q)-core. Then (s² − 1)(pq/(s − 1) − 1)/24 = (p + q + 1)(p − 1)(q − 1)/24 is Armstrong's average, first proved by Johnson.

## Proof

The case s = 1 is trivial: then a = 0, every partition is a 1-core, and both conjectured formulas give 0. In both settings only the empty bipartition occurs. For 4.7 with s = 1, Step 2(i) below forces y = x + 0 and v_0 = b; the s-set {0} is that of the empty partition. From now on s ≥ 2, so the denominators s − 1 below are nonzero.

Throughout, x_i (i ∈ Z/sZ) denotes the s-set of an s-core λ. That is, x_i is the smallest integer congruent to i mod s that is not in the beta-set of λ. The x_i are pairwise incongruent mod s and sum to C(s, 2). Conversely, every such set of s integers is the s-set of exactly one s-core (Fayers, Section 4.1).

**Step 1 (size of an s-core).** For an s-core with s-set X,

  |λ| = (Σ_i x_i² − Σ_{i=0}^{s−1} i²)/(2s) = (S(X) − s(s² − 1)/12)/(2s).

Here S(X) = Σ_i (x_i − x̄)² is the sum of squared deviations from the mean x̄ = (s − 1)/2. The first form is the standard abacus formula: write x_i = i + s·n_i, so that |λ| = Σ_i (s·n_i²/2 + i·n_i), as in Garvan–Kim–Stanton, Invent. Math. 101 (1990). The second form follows from Σ x_i = Σ i. The script `checks/size_and_covariance_check.py` confirms the formula for every s-core of size at most 24 with s ≤ 6.

**Step 2 (parametrisation; Fayers' argument).** Put δ = b − a, so δ generates Z/sZ.

- Let 𝒰 be the 0/1 vectors u = (u_i)_{i∈Z/s} with Σ u_i = a.
- Let 𝒱 be the 0/1 vectors with Σ v_i = b in the setting of 4.6, and the vectors of non-negative integers with Σ v_i = b in the setting of 4.7.

(i) Let T be the set of bicores. Then (λ, μ) ∈ T if and only if λ and μ are s-cores whose s-sets x, y satisfy, for some u ∈ 𝒰 and v ∈ 𝒱,

  y_i = x_{i+a} − a + s·u_i = x_{i+b} − b + s·v_i   for all i.   (∗)

The first equality, with u_i ∈ {0, 1}, is Fayers' Proposition 4.4 for C(s | 0,a), and Σ u_i = a follows by summing. In the setting of 4.6 the second equality is the same proposition for C(s | 0,b). In the setting of 4.7 we use Proposition 2.7(1a): (λ, μ) ∈ C(0 | 0,b) if and only if B^λ ⊆ B^μ + b. For s-cores the beta-set meets each class i + sZ in all the integers below its s-set element. So the containment says x_{i+b} ≤ y_i + b for every i. That is, y_i + b − x_{i+b} = s·v_i with v_i ≥ 0, and summing gives Σ v_i = b.

(ii) Fix (u, v) ∈ 𝒰 × 𝒱. Then (∗) forces x_{j+δ} = x_j + δ + s(u_{j−a} − v_{j−a}). Since δ generates Z/s, every x_j and y_j is determined once x_0 = k is chosen. The values are consistent around the cycle, because the increments sum to sδ + s(a − b) = 0. The x_j lie in pairwise distinct residue classes (x_j ≡ k + j). Changing k by 1 changes Σ x_j by s, so exactly one k gives Σ x_j = C(s, 2), and then Σ y_j = Σ x_j too. The resulting sets are the s-sets of s-cores λ, μ with ♦_i(λ) = x_{i−k} and ♦_i(μ) = y_{i−k}. So (λ, μ) ∈ T, and the vectors attached to it in (i) are the cyclic shifts of u and v by k. Conversely, (λ, μ) and the shift determine (x, y, k). Hence each pair (u, v) gives exactly one pair (bicore, shift c ∈ Z/s), whose attached vectors are (u, v) shifted by c. This is word for word the argument in Fayers' proof of Theorem 4.2; only (i) differs in the setting of 4.7.

(iii) So the map Ψ: 𝒰 × 𝒱 → T has fibres of size exactly s. The fibre of B is the set of the s simultaneous cyclic shifts of B's attached vectors, and they are distinct because the shift in (ii) is unique. Hence |T| = |𝒰||𝒱|/s, which recovers Fayers' counts, and

  average over T of (|λ| + |μ|) = average over (u, v) ∈ 𝒰 × 𝒱 of the size of Ψ(u, v).

**Step 3 (the size of Ψ(u, v)).** Walk around the cycle p_t = tδ (t = 0, …, s − 1). Put w_t = u_{p_t − a} and z_t = v_{p_t − a}, and let W_t = Σ_{r<t} w_r and Z_t = Σ_{r<t} z_r. Then

- x_{p_t} = K + q_t, where q_t = tδ + s(W_t − Z_t);
- y_{p_t − a} = x_{p_t} − a + s·w_t = K − a + r_t, where r_t = q_t + s·w_t = tδ + s(W_{t+1} − Z_t).

Here K is a constant. S(·) does not change under translation, so Step 1 gives

  |λ| + |μ| = (S(q) + S(r) − s(s² − 1)/6)/(2s).

**Step 4 (averaging).** Let (u, v) be uniform on 𝒰 × 𝒱. The map t ↦ p_t − a is a bijection of Z/s. So (w_t) is a uniform 0/1 string with a ones, (z_t) is uniform on 𝒱, and the two are independent. Both are exchangeable sequences with a fixed sum. For such a sequence, with single-entry variance σ², the prefix sums satisfy

  Cov(W_t, W_T) = κ·m(t, T),   m(t, T) = t(s − T)/s²  (t ≤ T),   κ = s²σ²/(s − 1).

This holds because the pairwise covariance of distinct entries is −σ²/(s − 1). The values are:

- For u: σ² = a(s − a)/s², so κ_U = a(s − a)/(s − 1).
- For v in the setting of 4.6: κ_V = b(s − b)/(s − 1).
- For v uniform over weak compositions of b into s parts (Bose–Einstein): σ² = b(s − 1)(b + s)/(s²(s + 1)), so κ_V = b(b + s)/(s + 1).

Now E q_t = tδ + t(a − b) = 0 and E r_t = a, for every t. Hence

  E S(q) = Σ_t Var q_t − (1/s)·Var(Σ_t q_t) = s²(κ_U + κ_V)[Σ_t m(t,t) − (1/s)Σ_{t,T} m(t,T)].

For r the u-part of the kernel is m(t+1, T+1). Since m vanishes when an argument is 0 or s, the same sums result, so E S(r) = E S(q). Finally Σ_{t=0}^{s−1} m(t,t) = (s² − 1)/(6s) and Σ_{t,T} m(t,T) = (s² − 1)/12. So E S(q) = E S(r) = s(s² − 1)(κ_U + κ_V)/12, and the average size is

  (2s(s² − 1)(κ_U + κ_V)/12 − s(s² − 1)/6)/(2s) = (s² − 1)(κ_U + κ_V − 1)/12.

For 4.6 this is (s + 1)(a(s − a) + b(s − b) − (s − 1))/12. For 4.7 it is ((s + 1)a(s − a) + (s − 1)b(b + s) − (s² − 1))/12 = ((s + 1)a(s − a) + (s − 1)(b − 1)(b + s + 1))/12. ∎

Companion: Conjecture 4.8 of the same paper (the coprime case s < t, charges (0, a)) is proved, also completely in Lean, in [simultaneous-core-bipartitions-coprime](../simultaneous-core-bipartitions-coprime/writeup.md). Together the two settle Fayers' Conjectures 4.6, 4.7 and 4.8.

## Lean check

The whole claim is checked in Lean 4 (v4.36.0, Mathlib v4.36.0), in `lean/`. There is no `sorry`, and only the standard axioms are used (`propext`, `Classical.choice`, `Quot.sound`). `lean/Check.lean` prints the axioms. Build with `lake build` in `lean/`.

- **Definitions as in the paper.** A partition is a weakly decreasing sequence of natural numbers that is eventually 0. Its nodes are the pairs (i, j) with j < λ_i. The (s | c)-content is the multiset of residues j − i + c_k mod s of all nodes of both components; for s = 0 the residues are integers. A bipartition is an (s | c)-core when no other bipartition has the same content (`Content.lean`, `IsCore`). This is Fayers' definition from Section 2.3.
- **Proposition 2.7, proved** for the charges that the conjectures use (`Prop27.lean`):
  - for s ≥ 1 and 0 ≤ a < s, (λ, μ) ∈ C(s | 0, a) exactly when B^λ_e ⊇ B^μ ⊇ B^λ_{e−s};
  - for s = 0 and b ≥ 0, (λ, μ) ∈ C(0 | 0, b) exactly when B^λ ⊆ B^μ + b.
- **For s = 1**, the content definition gives Fayers' convention C(1 | 0, 0) = {(∅, ∅)} (`isCore_one`).
- **Main theorems** (`Final.lean`): `fayers_4_6` and `fayers_4_7`. Under the hypotheses of the conjectures, the set of bicores is a nonempty finite set T, and 12·Σ_T(|λ| + |μ|) equals the conjectured numerator times |T|.
- **Inside the proof** (files `Partition` to `Main`): beta-sets and s-sets, the size formula, Proposition 4.4, the parametrisation of Step 2 with its exact s-to-1 count, the moment computations, and the final algebra.

## Computer checks (not part of the proof)

- `checks/avg46.py` and `checks/avg47.py` build Ψ(u, v) from Step 2 and average the sizes exactly. They match the conjectured formulas in all 122 cases with s ≤ 8 (4.6) and in all cases with s ≤ 6, b ≤ 6 (4.7). The number of distinct bicores obtained equals |𝒰||𝒱|/s.
- `checks/sym46.py` and `checks/sym47.py` redo Step 4 symbolically (sympy) from the covariance formulas and print a difference of 0 from the conjectured formulas.
- `checks/d.py` (with `c.py`) enumerates pairs of partitions of total size at most 16 directly from the beta-set definitions (Fayers' Proposition 2.7). It knows nothing of the parametrisation. Output is in `bf46.txt` and `bf47.txt`. In every case where the enumeration is complete (38 for 4.6, 29 for 4.7) the count and the average agree with the formulas. There are no mismatches. In the remaining cases the enumeration is not yet complete at size 16.
- `checks/size_and_covariance_check.py` checks the s-core size formula, the hypergeometric covariance and the two kernel sums.
- `checks/gen.py` checks the remark on s dividing t.

## Earlier claims

None found. Searches (27 Dec 2026) covered:
- GitHub: repository, code and issue search for the arXiv id, "Fayers", "bicores", "core bipartitions" and "simultaneous core bipartitions";
- the large AI-result collections (kolinhuang0427, sparklesviii23, MathNotSlop, kiwi-math-slopdrop, Caleshu, blakestone-x and others);
- Z. He's catalogue;
- DataCite and Zenodo, deleted records included ("core multipartitions", "simultaneous core", Fayers);
- the 10m-u open-problems catalogue;
- the papers citing Fayers that we could reach (arXiv 2508.00074; Stucky–Thiel–Williams, Algebraic Combin. 2024). Neither mentions these conjectures.

Fayers' publication list (QMUL) shows no later paper on core multipartitions or bicores, and the full text of the published European J. Combin. version could not be read (its Section 4, where the conjectures are, was not read); the arXiv v2 (July 2018) still states both conjectures as open. Ingredients used: Fayers' Propositions 2.7 and 4.4 and his proof of Theorem 4.2, and the Garvan–Kim–Stanton size formula. Earlier proofs of the special case a = 0 (Armstrong's conjecture) are by P. Johnson (2018) and V. Wang (2016).

## Status

- **Proved:** Conjectures 4.6 and 4.7 in full, with a complete Lean proof from Fayers' own definition of cores.
- **Computed, not written up as a theorem:** the same formula for every C(s | 0,a) ∩ C(t | 0,b) with s dividing t.
- **Elsewhere:** Conjecture 4.8 (s and t coprime, a = b) is proved in [simultaneous-core-bipartitions-coprime](../simultaneous-core-bipartitions-coprime/writeup.md).
