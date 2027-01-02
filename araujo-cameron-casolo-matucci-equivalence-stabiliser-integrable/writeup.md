# Which stabilisers of equivalence relations are derived groups?

**AI-assisted proof (Claude)**

**Source.** J. Araújo, P. J. Cameron, C. Casolo, F. Matucci, *Integrals of groups*, Israel J. Math. 234 (2019); [arXiv:1803.10179](https://arxiv.org/abs/1803.10179), Problem 10.10:

> Let X be a n-set and S\_n the symmetric group on X. Does there exist an equivalence relation ρ on X such that the group G ≤ S\_n of all permutations that preserve ρ is integrable in S\_n? We know this is false for the identity or universal relations; is it false for all equivalence relations? Such a group G is a direct product of wreath products S\_a ≀ S\_b of symmetric groups. As a preliminary step, we could ask whether a direct product of symmetric groups can be integrable.

A group H is an *integral* of G if H′ ≅ G, and G is *integrable* if it has an integral. G ≤ U is *integrable within U* if H′ = G for some H ≤ U; this is the terminology of Blyth–Fumagalli–Matucci, arXiv:2207.03259.

Write c\_a for the number of ρ-classes of size a. Then

  G = G(ρ) = ∏\_{a ≥ 1} (S\_a ≀ S\_{c\_a}),  where S\_1 ≀ S\_{c\_1} = S\_{c\_1}.

## Theorem A (the problem as printed: within S\_n)

For n ≥ 2, G(ρ) is never integrable within S\_n.

*Proof.* If H ≤ S\_n, then H′ ≤ A\_n. But G(ρ) contains a transposition: swap two points of a class of size ≥ 2, or, if every class is a singleton, G = S\_n. ∎

## Theorem B (abstract integrability)

G(ρ) is integrable if and only if c\_a = 0 for all a ≥ 3, c\_1 ≤ 2, c\_2 ≤ 2, and (c\_1, c\_2) ≠ (0, 2), (1, 2). In words, up to relabelling, ρ is one of:

- n ≤ 2, any ρ. Here G is 1, C\_2, or C\_2 (S\_2 ≀ S\_1).
- n = 3, classes of sizes 2, 1. Here G ≅ C\_2.
- n = 4, classes of sizes 2, 1, 1. Here G ≅ C\_2 × C\_2.
- n = 6, classes of sizes 2, 2, 1, 1. Here G ≅ C\_2 × D\_8.

So the answer to "is it false for all equivalence relations?" is no, in the abstract sense. The only nonabelian integrable case is {2,2,1,1} on six points. There G = S\_2 × (S\_2 ≀ S\_2) ≅ C\_2 × D\_8, whose integrals include D\_8 ≀ C\_2 (order 128). This is noted in the source (end of §3) and in Blyth–Fumagalli–Matucci, Example 2.4. We checked it by computer: `check_d8wrc2_derived.py` computes (D\_8 ≀ C\_2)′, a group of order 16 with the element-order statistics of C\_2 × D\_8.

## Corollary C (the preliminary question)

A finite direct product of symmetric groups ∏ S\_{m\_i} is integrable if and only if every m\_i ≤ 2, i.e. it is an elementary abelian 2-group.

## Proof of Theorem B and Corollary C

**Tool.** Suppose H′ = G, with G identified with a normal subgroup of H. Let Y = K/L be a section of G with K and L characteristic in G. Then K and L are normal in H, and conjugation gives ψ : H → Aut(Y). Since ψ(G) = ψ(H′) ≤ Aut(Y)′, every homomorphism χ from Aut(Y) to an abelian group kills ψ(G). So G is **not integrable** as soon as some g ∈ G has χ(ψ(g)) ≠ 1.

**Step 1: some class size a ≥ 5, or c\_1 ≥ 5.** Fix m ≥ 5 equal to such an a or to c\_1. Let Y be the product of all nonabelian minimal normal subgroups of G whose composition factor is A\_m. These are A\_m^{c\_m} (the base socle of S\_m ≀ S\_{c\_m}, when c\_m ≥ 1) and A\_{c\_1} (when c\_1 = m). Other factors contribute no nonabelian minimal normal subgroups: for a ≤ 4 the socle of S\_a ≀ S\_c is abelian, and a minimal normal subgroup meeting the base trivially would centralise it, which is impossible. So Y is characteristic and Y ≅ A\_m^k.

Aut(Y) = Aut(A\_m) ≀ S\_k, and (α\_1, …, α\_k; π) ↦ ∏ α\_i A\_m is a homomorphism onto the abelian group Out(A\_m): C\_2, or C\_2² for m = 6. Take g a transposition in one coordinate S\_m of the base (or in S\_{c\_1}). It induces an outer automorphism on one coordinate of Y and acts trivially on the others, so χ(ψ(g)) ≠ 1. Hence G is not integrable.

**Step 2: all class sizes ≤ 4 and c\_1 ≤ 4, but some c\_a ≥ 5 with a ∈ {2, 3, 4}.** Let R be the soluble radical of G (characteristic). The bases S\_a^{c\_a} (a ≤ 4) and S\_{c\_1} are soluble, so G/R ≅ ∏\_{a: c\_a ≥ 5} S\_{c\_a}. Apply the argument of Step 1 to the product of the A\_m-type minimal normal subgroups of G/R (m = some c\_a ≥ 5), with g a transposition of the top group S\_{c\_a}.

**Step 3: all a ≤ 4 and all c\_a ≤ 4, and c\_3 ≥ 1, or c\_4 ≥ 1, or c\_1 ∈ {3, 4}, or c\_2 ∈ {3, 4}.** Take Y = O\_3(G/O\_2(G)). Computing factor by factor:
- O\_2(S\_4 ≀ S\_c) = V\_4^c, O\_2(S\_3 ≀ S\_c) = 1, O\_2(S\_2 ≀ S\_3) = C\_2^3, O\_2(S\_2 ≀ S\_4) = C\_2^4 ⋊ V\_4, O\_2(S\_2 ≀ S\_2) = D\_8, O\_2(S\_4) = V\_4, O\_2(S\_3) = 1.
- Hence G/O\_2(G) is a direct product of copies of S\_3 ≀ S\_c (c ≤ 4; one for each of S\_3 ≀ S\_{c\_3} and S\_4 ≀ S\_{c\_4}), of S\_3 (from S\_{c\_1} with c\_1 ∈ {3,4}, and from S\_2 ≀ S\_{c\_2} with c\_2 ∈ {3,4}), and 2-groups that are killed.
- O\_3(S\_3 ≀ S\_c) = C\_3^c for c ≤ 4. For c = 3, a normal 3-subgroup projecting onto the top A\_3 would contain a commutator [(τ,1,1), b·t] whose image in (S\_3/C\_3)^3 is nonzero.
- So Y ≅ C\_3^k with coordinates, and Aut(Y) = GL(k, 3).

χ = det : GL(k,3) → {±1}. Take g to be a transposition in one base coordinate S\_3 or S\_4, a transposition of S\_{c\_1}, or a transposition of the top group S\_{c\_2}. It acts on Y by inversion on exactly one coordinate and trivially on the rest, so det ψ(g) = −1. Not integrable.

**Step 4: the rest.** Now c\_3 = c\_4 = 0, c\_1 ≤ 2 and c\_2 ≤ 2, so G = S\_{c\_1} × (S\_2 ≀ S\_{c\_2}) ∈ {1, C\_2, C\_2², D\_8, C\_2 × D\_8}. Abelian groups are integrable. D\_8 (the cases (c\_1,c\_2) = (0,2), (1,2)) is not integrable, a classical fact (source §3(b)). C\_2 × D\_8 ((c\_1,c\_2) = (2,2)) is integrable, as above. This proves Theorem B. (`check_aut_d8xc2.py`: Inn(C\_2 × D\_8) ≤ Aut′, as Part II's Theorem 3.2 requires.)

**Corollary C.** The same steps apply to G = ∏ S\_{m\_i}. Any m\_i ≥ 5 fails by Step 1. m\_i ∈ {3, 4} fails by Step 3: G/O\_2(G) has an S\_3 factor for each such m\_i, and a transposition inverts one coordinate of O\_3. If all m\_i ≤ 2, G is elementary abelian and hence integrable. ∎

## Earlier work

- Nothing in: our own results, GitHub issues, the MathNotSlop, 12fn, Toolblox, kolinhuang, KAVentures and kyleglsn22-spec READMEs, preprint indexes, or the full text of thatnealpatel/proofs.
- All nine OpenAlex citers of the two "Integrals of groups" papers were checked by title. We read the texts of Part II (arXiv 2008.13675), Blyth–Fumagalli–Matucci (2207.03259; it classifies 2-homogeneous subgroups of S\_n integrable within S\_n) and Kalithasan–Thomas (2602.18829, decidability). None treats Problem 10.10.
- The GitHub code search for the arXiv id finds only P. J. Cameron's own publication list.
- Not read: the journal versions, and "Integrale di un gruppo" (2026, thesis-type record).
