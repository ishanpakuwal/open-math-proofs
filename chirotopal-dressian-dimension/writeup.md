# Chirotopal Dressians of rank three are too big from 11 points on

**AI-assisted proof (Claude)**

**Source.** F. Cachazo, N. Early and Y. Zhang, *Color-Dressed Generalized Biadjoint Scalar Amplitudes: Local Planarity*, SIGMA 20 (2024), 016, [arXiv:2212.11243](https://arxiv.org/abs/2212.11243), Conjecture 13.6. This is a mathematical statement from physics: the fans in question organise the generalized biadjoint scalar amplitudes of Cachazo, Early, Guevara and Mizera.

**The conjecture** (k = 3, n points, everything modulo the n-dimensional lineality space):

1. each chirotopal Dressian Dr^χ(3,n) is a pure 2(n−4)-dimensional polyhedral fan;
2. Trop^χ G(3,n) = Dr^χ(3,n), that is, every χ-tropical Plücker vector is realizable;
3. a maximal cone of Trop G(3,n) lies either in no chirotopal tropical Grassmannian or in exactly 2^{2(n−4)} of them.

**Result.** Claims 1 and 2 are false for every n ≥ 11. For each such n there is a realizable uniform chirotope χ whose chirotopal Dressian contains a cone of dimension at least (n−1)(n−2)/6, modulo lineality. This is more than 2(n−4), and it grows quadratically in n, not linearly. Consequently Dr^χ(3,n) lies in no finite union of 2(n−4)-dimensional linear spaces, and Dr^χ(3,n) ≠ Trop^χ G(3,n).

**What is not claimed.** Claim 3 is untouched: the vectors we find outside Trop G(3,n) say nothing about it. The cases n = 9 and n = 10 are not settled here. The method cannot reach them: the special triples are collinear triples of a real point configuration (the dual picture), and the most such triples for 9 and 10 points is 10 and 12 (the orchard problem), which equals 2(n−4), not more. We show that the dimension is larger than conjectured for this χ; we do not decide whether the fan is pure of some larger dimension.

**What was known.** Antolini and Early ([arXiv:2411.07293](https://arxiv.org/abs/2411.07293)) proved claim 2 for n = 6, 7, 8, showed that the analogue for k = 4, n = 8 fails, and wrote that the rank three question "remains open". A. Guetz ([Zenodo 25214884](https://doi.org/10.5281/zenodo.25214884), 15 December 2026) claims equality for 1,271 of the 4,381 classes with n = 9 and leaves the rest open. For the positive chirotope the equality is a theorem (Speyer–Williams; Arkani-Hamed–Lam–Spradlin).

## Definitions

Let v_1, …, v_n ∈ ℝ³ with every minor det(v_a, v_b, v_c) ≠ 0, and let χ_abc be the sign of that minor (an alternating function of the labels). A vector π, with one real coordinate π_J for each 3-element set J, is in Dr^χ(3,n) if for all distinct L, a, b, c, d with

χ_Lab χ_Lcd = χ_Lac χ_Lbd = χ_Lad χ_Lbc

we have π_Lac + π_Lbd = min(π_Lab + π_Lcd, π_Lad + π_Lbc). This is Definition 13.2 of the paper. Trop G(3,n) is the set of π at which no nonzero element of the Plücker ideal has a unique term of least weight, and Trop^χ G(3,n) = Dr^χ(3,n) ∩ Trop G(3,n) (Definition 13.3).

The lineality space consists of the vectors π_J = Σ_{j∈J} x_j. It has dimension n, so claim 1 says "dimension 3n − 8" before dividing it out.

## Proof

**The points.** Put v(θ) = (cos θ, sin θ, sin 3θ). A direct computation gives

det(v(α), v(β), v(γ)) = −4 sin(α−β) sin(β−γ) sin(γ−α) sin(α+β+γ).

Fix a residue c. For t ∈ {0, 1/2} let v_i^t = v(π(i − (c+t)/3)/n) for i = 0, …, n−1, so that the last factor for labels i, j, k is sin(π(i+j+k−c−t)/n). Call a triple {i,j,k} *special* if i+j+k ≡ c (mod n).

- For t = 1/2 no minor vanishes. Let χ be this chirotope.
- For t = 0 exactly the special minors vanish, and every other minor has the same sign as for t = 1/2, because sin(πm/n) and sin(π(m−1/2)/n) have the same sign when n does not divide m.
- Two special triples share at most one label, since two labels of a special triple determine the third.

**The cone.** Let π = Σ_J s_J e_J + (lineality vector), with s_J ≥ 0 and the sum over special triples. We claim π ∈ Dr^χ(3,n). Take L, a, b, c', d with the three sign products equal. Lineality adds the same amount to all three sums, so we may drop it. Two of the six triples L** that share two labels cannot both be special, so special triples occur in at most one of the three pairs {Lab, Lc'd}, {Lac', Lbd}, {Lad, Lbc'}. If they occur in the first or third pair, or in none, the required equation reads 0 = min(nonnegative, 0). The remaining case cannot happen. Suppose Lac' or Lbd is special, and write p for the minors at t = 0. Then the Plücker relation

p_Lac' p_Lbd = p_Lab p_Lc'd + p_Lad p_Lbc'

has left side 0, while both products on the right are nonzero and have the signs of the corresponding products for χ, which are equal by assumption. A sum of two nonzero numbers of the same sign is not 0. ∎

**Its dimension.** The vectors e_J (J special) together with the lineality space span a space of dimension |S| + n, where S is the set of special triples. Indeed, if Σ s_J e_J + (Σ_{j∈J} x_j)_J = 0, then x_i + x_j + x_k = 0 for every non-special triple. For labels a ≠ b choose k, l such that both {k,l,a} and {k,l,b} are non-special triples (possible for n ≥ 6); so x_a = x_b. All x are equal, hence 0, and then all s_J are 0.

**Counting.** The n residue classes c split the C(n,3) triples, so for some c

|S| ≥ C(n,3)/n = (n−1)(n−2)/6.

This exceeds 2(n−4) exactly when (n−5)(n−10) > 0, so for all n ≥ 11. A cone with span of dimension |S| + n > 3n − 8 is not contained in finitely many subspaces of dimension 3n − 8. This refutes claim 1.

**Not realizable.** The space spanned by the cone has dimension N = |S| + n, so we can choose N triples J_1, …, J_N such that π_{J_1}, …, π_{J_N} are linearly independent functions on it. Any N > 3n − 8 maximal minors of a generic 3×n matrix are algebraically dependent: the matrix is A·[I | Y] with A of size 3×3, so its minors are det A times the minors of [I | Y], which involve 3(n−3) + 1 = 3n − 8 independent quantities. So there is a nonzero f in the Plücker ideal that uses only p_{J_1}, …, p_{J_N}. Two different monomials of f have weights that are different linear functions on the span of the cone. Finitely many hyperplanes do not cover the cone, so some π in it gives all monomials of f different weights. Then f has a unique term of least weight at π, and π ∉ Trop G(3,n). This refutes claim 2. ∎

## Lean

[ChirotopalDressian.lean](lean/ChirotopalDressian.lean) (Lean 4.36.0, Mathlib v4.36.0, one file) proves the whole result, with nothing assumed. The final theorem is `Chiro.conjecture_13_6_false`; it depends only on `propext`, `Classical.choice` and `Quot.sound`. It says that for every n ≥ 11 there are vectors in ℝ³ with all minors nonzero such that

- the chirotopal Dressian contains the image of the nonnegative orthant under an injective linear map from ℝ^{s+n}, with 6s ≥ (n−1)(n−2) and s > 2(n−4);
- it is not contained in any finite union of subspaces of dimension at most 2(n−4) + n;
- it is different from Trop^χ G(3,n), both as defined by Cachazo, Early and Zhang and in the version with signs of Antolini and Early (their Definition 2.4).

The Plücker ideal is defined there as the kernel of the map sending p_J to the corresponding minor of the generic 3×n matrix over ℤ.

To check: `lake env lean ChirotopalDressian.lean` in a Mathlib v4.36.0 checkout (about 10 seconds).

## Numeric check

[check.py](check.py) shares no code with the proof. For n = 11, 12, 13 (all residues) and n = 14, 15 (two residues) it reads χ off the determinants, tests the defining relations over every ordering of the labels at random points of the cone, and computes the dimension of the cone and the number of algebraically independent minors by exact arithmetic modulo a prime. It finds no violations ([check_output.txt](check_output.txt)). For n = 11 the cone has dimension 15 modulo lineality, against the conjectured 14.

## Credits and related work

- Line arrangements with many triangles built from triples with constant angle sum go back to Z. Füredi and I. Palásti, *Arrangements of lines with a large number of triangles*, Proc. AMS 92 (1984) (known to us from later papers; we did not read the original). In that language the special triples are pairwise vertex-disjoint triangles of the arrangement dual to our points.
- That the full Dressian Dr(3,n) has dimension of order n² was shown by S. Herrmann, A. Jensen, M. Joswig and B. Sturmfels, *How to draw tropical planes*, Electron. J. Combin. 16(2) (2009), R6, also using a packing of triples. What is new here is that this already happens inside the Dressian of a single realizable chirotope.
- For c = 0 the special triples are exactly the non-bases of the *elliptic matroid* T_n of M. Baker, J. Huh, M. Kummer and O. Lorscheid, *Lorentzian polynomials and matroids over triangular hyperfields 1* ([arXiv:2508.02907](https://arxiv.org/abs/2508.02907)), Definition 6.30; their Remark 6.31 already notes that T_n is realized by the n-torsion points of an elliptic curve. They study the Dressian of the matroid T_n itself (Conjecture 6.35), not the Dressian of a uniform chirotope. Z. He, *Cyclic triple matroids from Dressian rays to Euler characteristics* ([WRS-P011492](https://worldresearchstate.com/research/papers/WRS-P011492/v/1/), 20 December 2026), claims a proof of that conjecture. Neither treats chirotopal Dressians or Conjecture 13.6. Our degenerate configuration (on the real cubic curve Z(X² + Y²) = 3X²Y − Y³) is a real realization of T_n, and the new step is to perturb it to a uniform chirotope whose chirotopal Dressian contains all coordinate directions of the non-bases.
- Antolini and Early's rank four example is also a cone of coordinate vectors that is too large to be realizable.

**Earlier claims.** We searched arXiv, GitHub (repositories, code and issues), Zenodo/DataCite records and the papers citing the source and its follow-up, and found no earlier proof or counterexample. One recent preprint that cites Antolini and Early, E. Hendren, *The three-row law* ([Zenodo 25582326](https://doi.org/10.5281/zenodo.25582326)), does not treat this question (its text was searched).
