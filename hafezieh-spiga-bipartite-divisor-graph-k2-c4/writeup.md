# A finite group whose bipartite divisor graph is K2 + C4

**AI-assisted proof (Claude)**

**Source.** R. Hafezieh and P. Spiga, *An overview on the bipartite divisor graph for the set of irreducible character degrees*, [arXiv:1906.08515](https://arxiv.org/abs/1906.08515); Rocky Mountain J. Math. 50 (2020), 2073–2095. Question 4.7: "Is there a finite group G with B(G) isomorphic to the second graph in Figure 11?"

For a finite group G, B(G) is the bipartite graph on ρ(G) (primes dividing some character degree) and cd(G)* (nonlinear character degrees), with p ∼ m iff p | m. In the arXiv source, the second graph of Figure 11 has edges m2–m3, m4–m5, m5–m6, m6–m7, m4–m7: a disjoint union K2 + C4 (three primes, three nonlinear degrees; one prime dividing one degree, and two primes each dividing both of the other two degrees).

**Theorem.** Yes. Let p = 13, let E be the extraspecial group of order 13^5 and exponent 13, and let G = E ⋊ ⟨φ⟩ with φ of order 12 as below. Then cd(G) = {1, 6, 12, 169}, so B(G) ≅ K2 + C4 (13 — 169; 2 and 3 each adjacent to 6 and 12). |G| = 13^5 · 12 = 4,455,516.

## Construction

Write E = {(x, y, z) : x, y ∈ F\_13^2, z ∈ F\_13} with
(x, y, z)(x', y', z') = (x + x', y + y', z + z' + x·y').
This is extraspecial of order 13^5 and exponent 13 with centre Z = {(0, 0, z)}, and E/Z ≅ V = F\_13^4.
Let ζ = 2 (a generator of F\_13^×, order 12), D = diag(ζ^2, ζ), and
φ(x, y, z) = (Dx, D^{-1}y, z).
Since Dx · D^{-1}y' = x · y', φ is an automorphism of E of order 12 that fixes Z pointwise.

## Proof

Because |⟨φ⟩| = 12 is coprime to |E|, we can use Clifford theory with coprime extension (an invariant character of E extends to its inertia group, and the quotients are cyclic, so Gallagher gives only linear twists).

1. **Over the trivial character of E:** the 12 linear characters of G/E ≅ C12. Degree 1.
2. **Over a nontrivial λ ∈ Irr(E/Z):** these are linear characters of V. Under the dual action, φ acts on the coordinates of V* by (ζ^{-2}, ζ^{-1}, ζ^{2}, ζ) (up to ordering). A character λ supported only on the first and third coordinates has stabiliser ⟨φ^6⟩ (φ^6 = diag(1, −1, 1, −1)), so its orbit has size 6. Every other nonzero λ has trivial stabiliser: for 1 ≤ j < 12, the power φ^j fixes a nonzero vector only if j = 6. So its orbit has size 12. λ extends to its inertia group E⋊Stab(λ), and inducing gives degrees 6 or 12. There are 28 orbits of size 6 (giving 56 characters) and 2,366 orbits of size 12.
3. **Over a nonlinear θ ∈ Irr(E):** the 12 characters of degree 13^2 are determined by their central characters. φ fixes Z pointwise, so each θ is G-invariant. By coprimality θ extends to G, and by Gallagher gives 12 characters of degree 169.

Hence cd(G) = {1, 6, 12, 169}, ρ(G) = {2, 3, 13}, and B(G) is the edge 13–169 together with the 4-cycle 2–6–3–12–2. ∎

Consistency: 12·1 + 56·36 + 2366·144 + 144·169^2 = 4,455,516 = |G|, and the number of irreducible characters is 12 + 56 + 2366 + 144 = 2,578.

G has a normal nonabelian Sylow 13-subgroup and an abelian 13-complement, so it is of Lewis type one. This agrees with Theorem 4.5(iv) of the paper.

## Checks

`scripts/check_classes.py` builds G explicitly (4,455,516 elements). It checks on random samples that φ is an automorphism, and computes the conjugacy classes by orbit propagation under conjugation by generators. It finds **2,578 classes**, matching the character count above. It also lists the ⟨φ⟩-orbit sizes on V \ {0}: 2,366 of size 12 and 28 of size 6.

## Earlier work

- Our own results, GitHub issue/README/code searches ("1906.08515", "bipartite divisor graph", "Hafezieh"), the MathNotSlop, 12fn, Toolblox, kolinhuang, KAVentures and kyleglsn22-spec READMEs, Z. He's index.csv, isitsolved/journal and 10m-u/open-problems-catalog: nothing on this question.
- OpenAlex: the journal version (W2952627160) has no recorded citers. The later paper "Groups whose bipartite divisor graph for character degrees has five vertices" (IJMSI 2022) treats five vertices only (unread in full).
- The journal text (Rocky Mountain J. Math. 2020) is unread. It may differ from arXiv v1.
