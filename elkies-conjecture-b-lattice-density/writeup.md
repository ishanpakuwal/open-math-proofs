# Elkies' Conjecture B on lattice densities holds exactly when n < √k

**AI-assisted proof (Claude)**

**Lean status:** Complete. Both theorems are proved in Lean from Elkies' own definitions (`Elkies.conjectureB_iff`, `Elkies.conjectureB_false`, `Elkies.Delta_ge_family`). Huang's theorem is included as a copy of Mathlib's `Archive/Sensitivity.lean`, not assumed.

**Source.** Noam D. Elkies, *The still-Life density problem and its generalizations*, arXiv math/9905194 (1999), Section 5.

## The question

For a set S ⊆ ℤᵏ, a neighbour of x is a point at Euclidean distance 1 (so x ± eᵢ). Elkies defines Δₖ(n) as the largest upper density of a set S ⊆ ℤᵏ in which every point of S has at most n neighbours in S. He proves Δₖ(0) = Δₖ(1) = 1/2 for k ≥ 2, Δₖ(n) ≤ 2k/(4k − n), and that Δₖ(n) is nonincreasing in k. He then writes:

> In fact I have not been able to find a single S ∈ ℤ³ of maximal degree 2 and density > 1/2, or for that matter any S ∈ ℤᵏ of maximal degree < k and density > 1/2 = Δₖ(0). I thus propose, perhaps rashly, that
> **Conjecture B.** If 0 ⩽ n < k then Δₖ(n) = 1/2.

## Answer

Conjecture B holds exactly when n < √k. For every k ≥ 3 and every n with ⌈√k⌉ ≤ n < k it is false. The first failure is Δ₃(2) ≥ 109/216 > 1/2, which is the case Elkies singles out.

This follows quickly from work on the hypercube sensitivity problem, which never mentions Elkies' question:

- **Lower half (the conjecture holds for n < √k):** Huang's theorem (Annals of Math. 190 (2019)).
- **Upper half (the conjecture fails for ⌈√k⌉ ≤ n < k):** I. García-Marco and K. Knauer, *On sensitivity in bipartite Cayley graphs*, J. Combin. Theory Ser. B 154 (2022), arXiv 2009.00554, Corollary 6.7. It generalises the hypercube construction of Chung, Füredi, Graham and Seymour (J. Combin. Theory Ser. A 49 (1988)).

**Both halves of Theorem 1 rest on known theorems.** What is new here is the link to Elkies' conjecture, which takes only a short covering and averaging argument; a short explicit set in (ℤ/6)ᵏ, which is the Chung–Füredi–Graham–Seymour construction carried over to 6-cycles; a second family with much higher density (Theorem 2), giving Δₖ(k − 1) → 2/3; and a complete Lean proof of both theorems from Elkies' own definitions.

**Theorem 1.** Let k ≥ 2.
(a) If n < √k, then Δₖ(n) = 1/2.
(b) If ⌈√k⌉ ≤ n, then Δₖ(n) ≥ 1/2 + 6⁻ᵏ.

**Theorem 2.** For 0 ≤ n < k, Δₖ(n) ≥ 2(n + 1)/(3(k + 1)). This exceeds 1/2 when 4n > 3k − 1. In particular Δ₄(3) ≥ 8/15, and
  2k/(3k + 3) ≤ Δₖ(k − 1) ≤ 2k/(3k + 1),
so Δₖ(k − 1) → 2/3.

The smallest explicit sets are these:
- In ℤ³, the lift of a 109-point subset of the torus (ℤ/6)³. It has density 109/216, and every point has at most 2 neighbours in the set. A list of the 109 residues is in `scripts/delta3_2_set.txt`, and `scripts/check_delta3.py` checks it.
- In ℤ⁴, the set {x : x₁ + 2x₂ + 4x₃ + 5x₄ mod 15 ∈ {0, 1, 3, 4, 7, 9, 10, 12}}. It has density 8/15, and every point has exactly 3 neighbours in the set.

## Proof of Theorem 1

*Covering lemma.* Let m ≥ 3 and T ⊆ (ℤ/m)ᵏ. Let S be the preimage of T under x ↦ x mod m. Then S has density |T|/mᵏ. For each x ∈ S, the number of unit neighbours of x in S equals the degree of x mod m in the subgraph of the torus Cₘ □ ⋯ □ Cₘ induced by T. This holds because the 2k points x ± eᵢ map to 2k distinct torus neighbours when m ≥ 3.

(b) García-Marco and Knauer's Corollary 6.7 gives what is needed: the Cayley graph of the Coxeter group I₂(3)ᵏ is the torus C₆ᵏ, its largest subcube has dimension k, and it has 6ᵏ/2 + 1 vertices inducing maximum degree ⌈√k⌉. Here is a short explicit such set, used in the Lean proof. It is the Chung–Füredi–Graham–Seymour construction carried over to C₆, and n is any integer with n² ≥ k.
- Split the coordinates into the blocks {j : ⌊j/n⌋ = c}. There are at most n blocks, each of size at most n.
- Let G = {0, 1, 2} ⊂ ℤ/6, and let P(x) mean "some block has all its coordinates in G".
- Let X = {x : Σxᵢ even and P(x)} ∪ {x : Σxᵢ odd and not P(x)}, and let X′ be its complement.

*Degrees.* Neighbours have opposite parity, so two adjacent points of X (or of X′) differ in P.
- From the end where P holds, a step that destroys P must move a coordinate of a fully-G block out of G. Each point of G has at most one neighbour outside G, so there are at most n such steps.
- From the end where P fails, a step that creates P must complete a block that has exactly one coordinate outside G. Each point outside G has at most one neighbour in G, so there is at most one such step per block, and at most n steps in all.

*Size.* We have |X| − |X′| = Σ\_x (−1)^{Σxᵢ}(1 − 2·1\_{¬P}(x)) = −2 Σ\_x (−1)^{Σxᵢ} 1\_{¬P}(x). The last sum factors over blocks, and each block contributes Σ\_y (−1)^{Σy}(1 − 1\_{y∈Gᵇ}) = 0 − 1 = −1. So |X| − |X′| = ±2, and one of X, X′ has 6ᵏ/2 + 1 points.

By the covering lemma, the lift has density 1/2 + 6⁻ᵏ and maximum degree at most n. Note that k ≤ n² is all that is used, so this gives Δₖ(n) ≥ 1/2 + 6⁻ᵏ whenever n² ≥ k.

(a) The checkerboard gives Δₖ(n) ≥ 1/2. Now suppose S has maximum degree n < √k and upper density δ > 1/2. Take a large box B with |B ∩ S| ≥ (1/2 + ε)|B|. Each point of B lies in exactly 2ᵏ of the unit cubes x + {0,1}ᵏ with x ∈ B − {0,1}ᵏ, and there are |B|(1 + O(1/r)) such cubes. So some cube Q contains more than 2ᵏ⁻¹ points of S. The edges of Q are unit-neighbour pairs of ℤᵏ, so Huang's theorem gives a point of Q ∩ S with at least √k neighbours in Q ∩ S, contradicting n < √k. ∎

Remark (Δ₃(2) by computer). A SAT solver independently finds a 109-point set in (ℤ/6)³ in which every point has at most 2 neighbours. This confirms Theorem 1(b) in the case Elkies singled out, without relying on the cited corollary.

## Proof of Theorem 2

Fix k ≥ 2 and 0 ≤ n < k. Define two homomorphisms on ℤᵏ:
  σ(x) = x₁ + ⋯ + xₖ mod 3,  ψ(x) = 1·x₁ + 2·x₂ + ⋯ + k·xₖ mod (k + 1).
Let A = {0, 1, …, k − n − 1} ⊂ ℤ/(k+1), so |A| = k − n, and let
  S = {x ∈ ℤᵏ : σ(x) ∈ {0, 1} and ψ(x) ∉ A}.

*Density.* The map x ↦ (σ(x), ψ(x)) is onto ℤ/3 × ℤ/(k+1), since e₁ ↦ (1,1) and e₂ − e₁ ↦ (0,1). So S is a union of 2(n + 1) of the 3(k + 1) cosets of the kernel, and its density is 2(n + 1)/(3(k + 1)).

*Degrees.* Let x ∈ S. Moving to x ± eᵢ changes σ by ±1 and ψ by ±i.
- If σ(x) = 0, the points x − eᵢ have σ = 2 and are not in S. The points x + eᵢ have ψ-values ψ(x) + 1, …, ψ(x) + k, which are all the residues other than ψ(x). Since ψ(x) ∉ A, each of the k − n elements of A occurs exactly once, so exactly n of the x + eᵢ lie in S.
- If σ(x) = 1, the same argument applies with x − eᵢ in place of x + eᵢ.

So every point of S has exactly n neighbours in S. Finally, 2(n + 1)/(3(k + 1)) > 1/2 exactly when 4n > 3k − 1. The upper bound on Δₖ(k − 1) is Elkies' bound 2k/(4k − n). ∎

## What stays open

- The exact values. For example, Δ₃(2) lies between 109/216 and 3/5, where 3/5 is Elkies' bound, which he shows is not attained. Δₖ(k − 1) lies in [2k/(3k+3), 2k/(3k+1)].
- Elkies' question whether every Δₖ(n) is attained by a periodic set.

## Checks

- `scripts/check.py` checks Theorem 2 exactly over ℤ/3 × ℤ/(k+1) for 2 ≤ k ≤ 40 and all n < k, plus brute force on the tori (ℤ/15)⁴ and (ℤ/18)⁵, plus the 8/15 set.
- `scripts/check_delta3.py` builds the explicit sets X, X′ above for k = 2, …, 6 with n = ⌈√k⌉. It checks that the sizes are 6ᵏ/2 ± 1 and that every induced degree on C₆ᵏ is at most n. It also writes the 109-point set for Δ₃(2) to `delta3_2_set.txt`. A SAT solver independently finds a 109-point set as well.

## Lean

`lean/ElkiesConjectureB.lean` is a single file of 1,484 lines. It builds cleanly against Mathlib with Lean 4.36.0 in about 35 seconds once Mathlib is built (`lake env lean ElkiesConjectureB.lean`). All three main theorems use only the standard axioms (propext, Classical.choice, Quot.sound).

*Definitions (Elkies' own):*
- `nbrs S x` is the set of y ∈ S with Σ(xᵢ − yᵢ)² = 1, that is, Euclidean distance 1.
- `MaxDegLE S n` means every x ∈ S has `(nbrs S x).encard ≤ n`.
- `box k r` is {x : |xᵢ| < r}.
- `upperDensity S` is the limsup over r of |B\_r ∩ S| / |B\_r|.
- `Delta k n` is the sSup of the upper densities of sets with `MaxDegLE S n`.

*Main theorems:*
- `Elkies.conjectureB_iff (k n) (hk : 1 ≤ k) : Delta k n = 1/2 ↔ n^2 < k`.
- `Elkies.conjectureB_false : ¬ ∀ k n, n < k → Delta k n = 1/2`, which is the k = 3, n = 2 case.
- `Elkies.Delta_ge_family (hk : 2 ≤ k) (n) (hn : n < k) : 2(n+1)/(3(k+1)) ≤ Delta k n`. It is followed by `Δ₄(3) ≥ 8/15` as an example.

*Contents:*
- Part 0 is Mathlib's own `Archive/Sensitivity.lean` (Huang's theorem, by Barton, Commelin, Han, Hughes, Lewis and Massot, Apache 2.0). It is copied with its licence notice and changed only in its module header, because the Archive is not part of the compiled Mathlib.
- The density part never takes limits of counts directly. It uses one double-counting lemma over a finite set of translates, with |B\_{r+M}| / |B\_r| → 1.
- The lower half applies Huang's theorem to each unit cube x + {0,1}ᵏ.
- The upper half proves the size ±1 identity above by expanding a product over blocks.
- Theorem 2 counts the neighbours with the bijection i ↦ ψ(x) ± (i + 1) onto the nonzero residues mod k + 1.

Nothing is assumed or cited inside the Lean file.

## Earlier claims

No statement linking Elkies' Conjecture B to hypercube sensitivity was found (29 December 2026).

The mathematics of Theorem 1 is essentially in Huang (2019), Chung–Füredi–Graham–Seymour (1988), Potechin–Tsang (*A conjecture on induced subgraphs of Cayley graphs*, arXiv 2003.13166) and García-Marco–Knauer (2022), and credit for it belongs there. In particular, Potechin and Tsang's Corollary 2.3 is the torus version of part (a), proved by the same covering by unit cubes, and García-Marco and Knauer's Corollary 6.7 gives the sets behind part (b). Neither paper mentions ℤᵏ, infinite grids, densities or Elkies.

The searches covered:
- Elkies' paper itself: arXiv has a single version (1999); it also appeared in *Voronoi's Impact on Modern Science*, Book I (1998), which was not read.
- Potechin–Tsang and García-Marco–Knauer, read in full.
- The 11 works citing Elkies' paper in OpenAlex (the three on arXiv in full text). Salo–Törmä (*Finding codes on infinite grids automatically*) cite it only for a gluing argument.
- The 10 works citing García-Marco–Knauer (the nine on arXiv in full text), among them Popova's product graphs (arXiv 2609.32903).
- The works citing Huang's paper from 2025 and 2026, by title, and in full text those on products, tori, lattices or densities (among them Hong–Wu–Xia on Cartesian products, arXiv 2610.09483, and arXiv 2612.41885, 2609.33819 and a Zenodo note on signings over odd tori). None mentions ℤᵏ, Elkies or still-Life densities.
- GitHub issues, pull requests, code and READMEs (the arXiv id, "still-Life", "Conjecture B", Elkies, sensitivity), including the repositories joelcanary/lattice-density-lean, maomlab/game\_of\_life\_density\_conjecture and uk1su/life-game-research, which treat only two-dimensional problems.
- Zenodo, DataCite and indexes of AI-written preprints and results.
