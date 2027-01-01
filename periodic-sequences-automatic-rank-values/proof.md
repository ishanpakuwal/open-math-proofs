# Possible k-ranks of periodic sequences when k and the period are not coprime

Source: S. Kreczman, L. Prigioniero, E. Rowland, M. Stipulanti, "Magic numbers in periodic sequences", WORDS 2023 (LNCS 13899), arXiv 2304.03268. Their Theorem 1 gives the set of k-ranks of sequences in Per(ℓ) when gcd(k, ℓ) = 1. Their conclusion: "for k-automatic and k-regular sequences with period length ℓ, we give a characterization provided that k and ℓ are coprime. For such sequences, the general case looks more intricate ... we are currently working on the generalization ... to the case where no condition on k and ℓ is specified." No later paper by the authors found.

Notation (as in the paper). Per(ℓ): integer sequences with least period ℓ. k-kernel ker_k(s) = {s(k^e n + j)_n : e ≥ 0, 0 ≤ j < k^e}; rank_k(s) = |ker_k(s)|. For ℓ ≥ 2 write ℓ = a·b with every prime of a dividing k and gcd(b, k) = 1 (a = "k-part" of ℓ). ord_b(k) = multiplicative order (ord_1 = 1).

## Theorem A (k-part divides k)
Let k ≥ 2, ℓ = ab ≥ 2 with 1 < a, a | k, gcd(b, k) = 1. Then {rank_k(s) : s ∈ Per(ℓ)} equals

  R = { 1 + Σ_{i=1}^r b_i d_i : 1 ≤ r ≤ a, b_i | b, d_i | ord_{b_i}(k), lcm(b_1,…,b_r) = b, and not (r = 1 and b = 1) }.

(With a = 1 this would be the paper's Theorem 1, {b d : d | ord_b(k)}.) Covers every squarefree ℓ.

Proof. Let o = ord_b(k), C = {k^e mod ℓ : e ≥ 1}.
Step 1 (kernel). ker_k(s) = {s} ∪ {s(cn + y) : c ∈ C, y ∈ Z_ℓ}. "⊆": s(k^e n + j) depends on k^e, j mod ℓ; e = 0 gives s. "⊇": given e ≥ 1 and y, pick e' ≥ 1 with e' ≡ e (mod o) and k^{e'} ≥ ℓ. Then k^{e'} ≡ k^e mod a (both ≡ 0, as a | k) and mod b, so mod ℓ; take j = y mod ℓ < k^{e'}.
Step 2 (CRT). Let t_x(z) = s(N(x, z)) for x ∈ Z_a, z ∈ Z_b, N the CRT inverse. For c ∈ C, c ≡ 0 mod a, so s(cn + y) = t_{y mod a}(c n + y mod b). Let G = {z ↦ cz + w on Z_b : c ∈ ⟨k⟩ ≤ Z_b^*, w ∈ Z_b}, a group acting on functions Z_b → ℤ by t ↦ t∘g. As y runs over Z_ℓ and c over C, (y mod a, c mod b, y mod b) runs over Z_a × ⟨k⟩ × Z_b. So the basin {s(cn+y)} = ⋃_{x ∈ Z_a} G·t_x, a union of G-orbits; orbits are equal or disjoint. Basin elements are b-periodic and s has least period ℓ > b, so s is not in the basin. Hence rank_k(s) = 1 + Σ_{O ∈ S} |O|, S = {G·t_x : x ∈ Z_a}, |S| ≤ a.
Step 3 (orbit sizes). If t has least period b' | b, G acts on it through G' = {z ↦ cz + w on Z_{b'} : c ∈ ⟨k mod b'⟩}, |G'| = b'·o', o' = ord_{b'}(k). A translation z ↦ z + w fixes t only if w ≡ 0 (least period b'), so Stab(t) meets the normal subgroup of translations T trivially and embeds in G'/T ≅ ⟨k mod b'⟩ (cyclic, order o'). So |G'·t| = b'·d with d = o'/|Stab| dividing o'. Conversely for every d | o' there is t of least period b' with |G'·t| = b' d: t(z) = the index of the orbit of z under z ↦ k^d z on Z_{b'} (0 the orbit {0}); this is the paper's Theorem 1 construction (there rank_k = orbit size, their Lemma 3), giving exactly b'd: if t∘g = t for g(z) = cz + w, then z = 0 gives t(w) = t(0), so w = 0 (the orbit of 0 is {0}); z = 1 gives c·1 in the orbit of 1, so c ∈ ⟨k^d⟩; conversely ⟨k^d⟩ fixes t. So |Stab| = o'/d and |orbit| = b'o'/(o'/d) = b'd. Also t has least period b', since t(p) = t(0) forces p = 0. For b' = 1, |orbit| = 1.
Step 4 (least period of s). The periods of s mod ℓ form a subgroup of Z_a × Z_b, hence H_a × H_b. So s ∈ Per(ℓ) iff (i) x ↦ t_x has no nonzero period in Z_a, and (ii) the t_x have no common nonzero period in Z_b, i.e. lcm_x(least period of t_x) = b. All members of an orbit have the same least period (c invertible).
"⊆": with S as in Step 2, r = |S| ≤ a, types (b_O, d_O) by Step 3, lcm_O b_O = b by (ii). If r = 1 and b = 1, all t_x lie in one orbit of a constant, so all t_x are equal, contradicting (i) (a > 1).
"⊇": given r, (b_i, d_i), take orbits O_1..O_r of these types with pairwise disjoint value sets (relabel values), so pairwise distinct. If r ≥ 2: t_0 ∈ O_1, t_x ∈ O_{x+1} for 1 ≤ x ≤ r−1, t_x ∈ O_r for x ≥ r. t_0's value occurs at no other x, so (i) holds; (ii) holds by lcm = b. If r = 1 then b > 1, |O_1| ≥ b_1 = b ≥ 2; take t_0 ≠ t_1 = … = t_{a−1} in O_1. Then S = {O_1..O_r} and rank = 1 + Σ b_i d_i. ∎

## Theorem B (period a power of k)
For k ≥ 2, m ≥ 1: {rank_k(s) : s ∈ Per(k^m)} = [m + 2, N_m], N_m = 1 + k + … + k^m.

Proof. Write u_{e,j}(n) = s(k^e n + j). u_{e,j} has period dividing k^{m−e}.
Upper: for e ≥ m, u_{e,j} is the constant s(j mod k^m) = u_{m, j mod k^m}; so ker ⊆ {u_{e,j} : e ≤ m, j < k^e}, at most N_m elements.
Lower: s is not k^{m−1}-periodic, so s(n) ≠ s(n + k^{m−1}) for some n. For each e < m let j_e = n mod k^e and w_e = u_{e,j_e}. Then w_e is k^{m−e}-periodic but not k^{m−1−e}-periodic. For e < e', w_{e'} is k^{m−e'}-periodic, hence k^{m−1−e}-periodic, so w_e ≠ w_{e'}. This gives m distinct non-constant members, plus at least 2 constants (every value of s occurs as a constant u_{m,j}, and s takes ≥ 2 values). So rank ≥ m + 2.
Children: ker(s) = {s} ∪ ⋃_{d<k} ker(c_d), c_d(n) = s(kn + d), since u_{e+1, d + k j'} (n) = c_d(k^e n + j'). s has least period k^m, the c_d have period | k^{m−1}, so s ∉ ⋃.
Values. m = 1: s = (v_1, …, v_{r−1}, v_r, …, v_r) with r distinct values, 2 ≤ r ≤ k: v_1 occurs once per period so s ∈ Per(k); ker = {s} ∪ r constants, rank r + 1 ∈ [3, k+1].
m ≥ 2, induction. Let X ∈ Per(k^{m−1}) with rank t ∈ [m+1, N_{m−1}], u ≠ v two values of X. Children: c_0 = X; for d ≥ 1, c_d is either (0) the constant v, (1) a constant with a fresh value, or (y) a sequence with fresh values and period dividing k^{m−1} of rank y ∈ [3, N_{m−1}] (exists by induction: [3, N_{m−1}] ⊆ ⋃_{m' ≤ m−1} [m'+2, N_{m'}]). Then u occurs in s only at positions ≡ 0 mod k, so any period p of s has k | p, p = kp', and X(n + p') = X(n), so k^{m−1} | p': s ∈ Per(k^m). The constant v lies in ker(X); fresh-valued kernels are disjoint from all others. So rank = 1 + t + Σ_{d=1}^{k−1} y_d, y_d ∈ [0, N_{m−1}] \ {2}.
If k ≥ 3: the sum of k − 1 ≥ 2 such y covers [0, (k−1)N_{m−1}] (2 = 1 + 1; N_{m−1} ≥ k + 1 ≥ 4, and a sum N_{m−1}·q + 2 is written with 3 + (N_{m−1} − 1) in place of N_{m−1} + 2, so the sumset has no gap), so rank covers [m+2, 1 + kN_{m−1}] = [m+2, N_m].
If k = 2, m ≥ 3: t ranges over [m+1, 2^m − 1], at least two consecutive values, which fills the gap y = 2; rank covers [m+2, 2^{m+1} − 1].
k = 2, m = 2: the construction gives 4, 5, 7; rank 6: s = (0, 1, 2, 0) (kernel: s, (0,2), (1,0), 0, 1, 2). ∎

## Checks
Brute force over all set partitions (rank depends only on the partition of Z_ℓ): ~/work/mag/rb.c, formula.py, cmp.sh. Theorem A formula (and the paper's Theorem 1) equal brute force for all k ∈ {2,…,10,12}, ℓ ≤ 12 where a | k (96 pairs). Theorem B: brute force k = 2 (ℓ = 2, 4, 8), k = 3 (3, 9), k = 4 (4), k = 6 (6).
Open: general k-part (e.g. k = 2, ℓ = 12: [5, 22] ∪ {24, 27}; k = 6, ℓ = 4: {5, 6, 8, 9}).
