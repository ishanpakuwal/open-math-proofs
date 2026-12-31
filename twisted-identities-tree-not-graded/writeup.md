# Twisted identities need not form a graded poset when the Coxeter graph is a tree

**AI-assisted proof (Claude)**

## The question

Axel Hultman, *Twisted identities in Coxeter groups*, J. Algebraic Combin. 28 (2008) 313–332 (arXiv math/0702192), Section 6.

Let (W, S) be a Coxeter system and θ an involutive automorphism of W with θ(S) = S. The set of *twisted identities* is

  ι(θ) = { θ(w⁻¹) w : w ∈ W },

and Br(ι(θ)) is ι(θ) with the order induced from the Bruhat order of W. Hultman shows that Br(ι(θ)) need not be graded (his example is the affine group Ã₂, whose Coxeter graph is a triangle), conjectures that it is graded for finite W (Conjecture 6.1), and asks:

> **Question 6.2.** Is Br(ι(θ)) graded whenever the Coxeter graph of W is a tree?

Hultman's "graded" is defined for locally finite posets with a minimum element, so infinite W (affine ones included) are in scope; Br(ι(θ)) always has minimum e. The question was posed as a possible route to Conjecture 6.1.

Conjecture 6.1 was proved by Hansson (arXiv 1502.03598, Theorem 3): ι(θ) is graded for every finite W. So a tree can fail only when W is infinite, and the example below is affine, exactly that case.

Hultman's Theorem 4.6 (the NOF property) gives gradedness for trees that contain a θ-fixed node. C̃₃ with the flip has no fixed node, and s₁θ(s₁) = s₁s₂ has order 3, so that theorem does not apply, consistent with the example. The question is still open for infinite W in the sources we could find (see "Earlier work").

## Result

**Theorem.** The answer to Question 6.2 is no. Let W be the affine Weyl group C̃₃, with Coxeter graph the path

  s₀ —4— s₁ —3— s₂ —4— s₃

(a tree), and let θ be the diagram flip sᵢ ↦ s₃₋ᵢ. Then Br(ι(θ)) is not graded. Concretely, the element

  v = s₁s₀s₁s₂s₃s₂s₁s₀s₁s₂s₃s₂  (length 12)

lies in ι(θ), and the interval [e, v] of Br(ι(θ)) has two maximal chains, one with 5 steps and one with 6.

Short chain (lengths 0, 2, 4, 6, 8, 12):

  e < s₀s₃ < s₀s₁s₂s₃ < s₀s₁s₀s₃s₂s₃ < u = s₀s₁s₀s₁s₂s₃s₂s₃ < v.

Long chain (lengths 0, 2, 4, 6, 8, 10, 12):

  e < s₀s₃ < s₀s₁s₂s₃ < s₀s₁s₀s₃s₂s₃ < s₀s₁s₀s₂s₁s₃s₂s₃ < s₀s₁s₂s₃s₂s₁s₀s₁s₂s₃ < v.

Words are read left to right as products of generators. The flipped word v' = s₂s₃s₂s₁s₀s₁s₂s₃s₂s₁s₀s₁ = θ(v) behaves the same way.

## Proof

**Representation.** W acts faithfully on ℤ⁴ through its Tits (geometric) representation, using the generalized Cartan matrix of affine type C₃,

  A = [[2,−1,0,0],[−2,2,−1,0],[0,−1,2,−2],[0,0,−1,2]],  sᵢ(αⱼ) = αⱼ − Aᵢⱼ αᵢ.

All arithmetic is exact in integers. The right descent set of w is { i : w(αᵢ) < 0 }, so lengths are exact. Because A\_{θi,θj} = A\_{ij}, θ is conjugation by the reverse permutation matrix P.

**Membership.** ι(θ) is the orbit of e under the moves x ↦ θ(s) x s (s ∈ S), since θ((ws)⁻¹)(ws) = θ(s)·θ(w⁻¹)w·s. scripts/ex.py walks this orbit and finds every element of both chains in it, which gives an explicit w with θ(w⁻¹)w equal to each chain element.

**Comparabilities.** Each consecutive pair in both chains is a Bruhat relation in W, checked with the standard lifting recursion (choose s with ws < w; if us < u then u ≤ w ⇔ us ≤ ws, else u ≤ w ⇔ u ≤ ws).

**Parity.** Every twisted identity has even length: det(θ(w⁻¹)w) = det(w)² = 1 in the reflection representation (P² = 1, so det P cancels), while det(x) = (−1)^ℓ(x) for every x ∈ W. So in Br(ι(θ)) an element can lie strictly between two elements whose lengths differ by 2 only if it has odd length, which is impossible. Every step of length difference 2 is therefore a cover. This settles every step of the long chain and the first four steps of the short one.

**The jump u < v.** Here ℓ(u) = 8 and ℓ(v) = 12, so a twisted identity strictly between them would have length 10. The Bruhat interval (u, v) of W has exactly 30 elements (computed). The only twisted involutions among them (elements x with θ(x) = x⁻¹, a necessary condition for a twisted identity) are

  s₀s₁s₀s₁s₂s₁s₃s₂s₃ and s₁s₀s₁s₃s₂s₁s₀s₃s₂,

both of length 9, so by the parity remark neither is a twisted identity. Hence u ⋖ v in Br(ι(θ)), and the short chain is maximal.

So [e, v] has maximal chains of lengths 5 and 6, and Br(ι(θ)) is not graded. ∎

**What is by computer.** The 30-element interval (u, v) and the membership witnesses are computed ([scripts/ex.py](scripts/ex.py)). A second, independent program (also a Cartan-matrix representation with Bruhat order by lifting) agrees: 366 elements of W lie below v, 28 of them twisted involutions and 21 twisted identities; exactly two twisted involutions lie strictly between u and v, both of length 9; and v is the only non-graded element of ι(θ) below v. The script also reproduces Hultman's own non-graded example for Ã₂ ([scripts/tw.py](scripts/tw.py)).

## Other trees (computed, not proved)

[scripts/t2.py](scripts/t2.py) computes Br(ι(θ)) for every element of length at most 14 (θ the obvious diagram flip in each case):

| Coxeter graph (tree) | non-graded below length 14? |
|---|---|
| path 4–3–4 (C̃₃) | yes, 6 elements, first at length 12 |
| path 5–3–5 (hyperbolic) | yes, first at length 14 |
| path 3–4–3–4–3 | yes, first at length 12 |
| path 4–4–3–4–4 | yes, first at length 12 |
| two-centred tree on 6 vertices, leaf edges 4, centre edge 3 | yes, first at length 12 |
| path ∞–3–∞ | no |
| path 3–3–3–3–3 (type A₆, finite; graded by Hansson) | no |
| path 4–3–3–3–4 (C̃₅) | no |
| path 3–∞–3–∞–3 | no |
| paths 4–5–4 and 3–5–3 | no |
| two-centred trees with edges 3/3, 3/5 and ∞/3 | no |

In every failure the bad element has length 12 or 14 and chains differing by one step, with the same pattern as above: a jump of length 4 in which every intermediate twisted involution has odd length. A remark only, and only up to length 14: in this range every failure contains a pair of edges labelled 4 or 5 swapped by θ and separated by a single 3-edge (or adjacent to each other); trees whose labels are all 3 or ∞, and C̃₅ (4–3–3–3–4, where the 4-edges are farther apart), stayed graded, though C̃₅ might fail at greater length. We have no proof that any infinite tree gives a graded poset.

## Lean

The Theorem is proved in Lean 4.36 with Mathlib ([lean/HultA.lean](lean/HultA.lean), 11,343 lines; [lean/HultB.lean](lean/HultB.lean), 231 lines), with standard axioms only and no `native_decide`. Headlines: `Hult.not_graded : ¬ Graded` and `Hult.two_chain_lengths` (the two maximal chains of [e, v], with 6 and 7 elements), plus `Hult.v_eq` (v is the word above).

- **The group is the Coxeter group itself.** W is Mathlib's `MX.Group`, the group presented by the Coxeter matrix of C̃₃ (path 4–3–4). θ is the automorphism of `MX.Group` that swaps sᵢ and s₃₋ᵢ, defined by the universal property. Length is Mathlib's `CoxeterSystem.length` and reflections are `CoxeterSystem.IsReflection`. The Bruhat order is the reflexive–transitive closure of u → ut (t a reflection, ℓ(u) < ℓ(ut)). ι(θ) = {θ(w⁻¹)w} carries the induced order, covers are covers in that order, and `Graded` says that in every interval all maximal chains have the same length. So no matrix model has to be identified with C̃₃.
- **Exact lengths up to 12** come from braid-move normal forms in `MX.Group`: 1,070 words (the elements of length ≤ 12), each with a proof, by explicit braid moves and cancellations (5,693 moves in all), that sᵢ times a normal form is again a normal form.
- **The integer reflection representation ρ** is used only to tell normal forms apart and to rule out Bruhat steps. Its faithfulness is not assumed. A reflection t has ρ(t) − 1 of rank one, so all 2×2 minors vanish. Up-closures of finite sets of normal forms under steps that pass this test then bound everything above u (up to length 10), and above each candidate z (up to length 12).
- **Twisted identities** have even length (through Mathlib's `lengthParity`) and satisfy Pρ(c)Pρ(c) = 1, where P is the flip matrix. Between u and v only four normal forms of length 10 pass this test, and none of them lies below v.

The folder lean/ is a Lake project (Lean 4.36.0, Mathlib v4.36.0); `lake exe cache get && lake build` builds it. The build needs about 13 GB of memory, most of it for the Mathlib import and the kernel checks.

## Earlier work

- Hultman 2008 (journal version, same Question 6.2) and the arXiv version.
- Hansson, arXiv 1502.03598: Conjecture 6.1 (finite W) proved. Credit to Hansson for the finite case of every tree.
- Hansson's 2018 thesis (abstract) and the citing papers we looked at (arXiv 1712.00264, 2307.02473, 1704.08329, 2108.12020) do not treat infinite trees.
- Unread: Hansson's 2018 Linköping thesis (only the abstract), Abdallah–Hansson–Hultman, "Topology of posets with special partial matchings" (2019), and Marberg's 2018 JCTA paper on the word property.
- No earlier claim found in: GitHub issues, code and README searches, indexes of AI-written preprints and results, DataCite (Zenodo), and the citing papers listed above.

## Files

- [scripts/ex.py](scripts/ex.py): exact integer check for C̃₃ (run `python3 ex.py 12`).
- [scripts/tw.py](scripts/tw.py): floating-point general version; reproduces Hultman's Ã₂ example.
- [scripts/t2.py](scripts/t2.py): survey of trees (run `python3 t2.py 14`).
- [lean/](lean): the Lean proof (see "Lean" above); [scripts/lean-generator/](scripts/lean-generator) writes it (`python3 emit.py && python3 split.py`).
