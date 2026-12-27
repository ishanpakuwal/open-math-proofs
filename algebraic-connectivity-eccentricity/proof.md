# A lower bound for algebraic connectivity from far-apart vertices

**AI-assisted proof (Claude)**

**Status.** Hand proof, found with AI assistance on 2026-12-25.
Both theorems are fully checked in Lean 4 (`AlgebraicConnectivity.lean`), against the definitions and statement copied from google-deepmind/formal-conjectures. It has no `sorry` and uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. Details are in the last section.

Theorem 1 is Conjecture 1 of Barrett, Evans, Hall and Kempton, *New conjectures on algebraic connectivity and the Laplacian spread of graphs*, [arXiv:2201.04225](https://arxiv.org/abs/2201.04225), listed as "research open" in formal-conjectures on 2026-12-25.

**Claimed earlier.** Z. He, "Algebraic connectivity from eccentricity counts: a quadratic bound and balanced minimizers" ([Zenodo 25123330](https://zenodo.org/records/25123330), 12 December 2026), states the same bound, and also the exact minimum and the graphs attaining it when 2 to n − 2 vertices are far-apart ones. Zenodo deleted the record as spam on 18 December. We read the statements in the [paper](https://github.com/eli3360593302-hue/published-preprints/blob/main/papers/n1212-p02-37080-eccentricity-fiedler-cut-minimum/v1.0/Algebraic%20connectivity%20from%20eccentricity%20counts%20-%20a%20quadratic%20bound%20and%20balanced%20minimizers.pdf), not its proofs. Theorem 1 is the same bound. The proof here was found separately and is checked in Lean. [Gausz/behk-conjecture1](https://github.com/Gausz/behk-conjecture1) had earlier checked the bound by computer for n ≤ 12 and conjectured the equality case. [Presencis-com/formal-proofs](https://github.com/Presencis-com/formal-proofs) (23 December 2026) also has a Lean proof of the conjecture for all n ≥ 2. We read its statement and did not compile it.

## Statement

G is a graph on n ≥ 2 vertices, λ = λ₂(G) its algebraic connectivity, D the set of vertices of eccentricity at least 3 (all vertices if G is disconnected), k = |D|/2, m = n − 2k = |V∖D|. Let g(t) = t² − (m+k+1)t + m; note m+k+1 = n−k+1. Let f be the smaller root of g.

**Theorem 1.** λ ≥ f.

**Theorem 2.** If G is connected and D ≠ ∅, then λ = f exactly when G is a *balanced double broom*: V = P ∪ Q ∪ R ∪ {a,b}, |P| = |Q| = k ≥ 1, D = P ∪ Q, a∼b, every vertex of P is adjacent to a, every vertex of Q to b, every vertex of R to both a and b, and all other edges lie inside P, inside Q or inside R.

## Setup

g(1) = −k ≤ 0, so f ≤ 1, and λ ≥ 1 needs no proof. If G is disconnected, then m = 0 and f = 0 = λ. So let G be connected and 0 < λ < 1. It suffices to show g(λ) ≤ 0, that is

(★) (m − λ)(1 − λ) ≤ kλ.

Let x be an eigenvector: λx_w = Σ_{z∼w}(x_w − x_z) for all w, and Σx = 0. Among ordered nonadjacent pairs of distinct vertices choose (u,v) with M = x_u − x_v maximal. Then M > 0. Otherwise x is constant on every nonadjacent pair, so x is in the kernel of the Laplacian of the complement and λ = n > 1. Scale so M = 1. Thus

(1) x_w ≤ x_u for every w not adjacent to v, and x_w ≥ x_v for every w not adjacent to u.

Let S = N(u), T = N(v), X = x_u, Y = −x_v, so X + Y = 1.

**u and v have no common neighbour.** Subtract the equations at u and v: λ = Σ_{w∈S}(X − x_w) + Σ_{w∈T}(x_w + Y). A common neighbour contributes 1 in total. A w in only one of S, T contributes at least 0 by (1). So λ ≥ |S∩T|, hence S∩T = ∅. In particular d(u,v) ≥ 3 and u,v ∈ D.

Put α_c = X − x_c ≥ 0 for c ∈ S and β_c = x_c + Y ≥ 0 for c ∈ T (signs by (1)). The equations at u and v say

(2) Σ_S α_c = λX, Σ_T β_c = λY.

So X, Y ≥ 0. For c∈S, c'∈T: x_c − x_{c'} = 1 − α_c − β_{c'} ≥ 1 − λ > 0.

Replacing x by −x if necessary, assume Δ = X − Y ≥ 0. Put s = λΔ/(2−λ), so 0 ≤ s < 1.

## The weighted sum

For w ∈ V let
- F_w = Σ_{c∈S, c∼w}(x_c − x_w) if w ∉ S, and F_w = 0 if w ∈ S;
- G_w = Σ_{c∈T, c∼w}(x_w − x_c) if w ∉ T, and G_w = 0 if w ∈ T;
- H_w = (1+s)F_w + (1−s)G_w + 2s·x_w.

Edges inside S cancel in Σ_{c∈S}Σ_{w∼c}(x_c − x_w), so Σ_w F_w = λΣ_S x_c = λX(|S| − λ) by (2). Likewise Σ_w G_w = λY(|T| − λ). With Σx = 0,

(3) Σ_w H_w = λ(1+s)X(|S| − λ) + λ(1−s)Y(|T| − λ).

Write B = (1−λ)[(1+s)X + (1−s)Y] = (1−λ)(1+sΔ).

**Claim.** Let e_w = (1+s)(λX − α_w) for w∈S, e_w = (1−s)(λY − β_w) for w∈T, and e_w = 0 otherwise. Then H_w ≥ B + e_w if w ∉ D, and H_w ≥ −λ/2 + e_w if w ∈ D.

*Proof.* First let w ∉ S∪T (this includes u and v). By (1), −Y ≤ x_w ≤ X. Let j, l be the numbers of neighbours of w in S and T. If j ≥ 1 then F_w ≥ j(X − x_w) − Σ_Sα ≥ X − x_w − λX. If l ≥ 1 then G_w ≥ x_w + Y − λY.

- *j, l ≥ 1.* H_w ≥ (1+s)(X − x_w − λX) + (1−s)(x_w + Y − λY) + 2s x_w = B. If w ∉ D, then w is at distance ≤ 2 from both u and v (and is neither), so this case applies. If w ∈ D, use B > 0 > −λ/2.
- *j ≥ 1, l = 0.* H_w ≥ (1+s)(1−λ)X − (1−s)x_w ≥ (1+s)(1−λ)X − (1−s)X = −X(λ(1+s) − 2s) =: −p.
- *j = 0, l ≥ 1.* H_w ≥ (1−s)(1−λ)Y + (1+s)x_w ≥ −Y(λ(1−s) + 2s) =: −q.
- *j = l = 0.* H_w = 2s x_w ≥ −2sY.

The choice of s gives p = q: p − q = λΔ + sλ − 2s = 0. Also p + q = λ + sλΔ − 2sΔ = λ(1 − Δ²). So p = q = λ(1−Δ²)/2 ≤ λ/2. Finally 2sY ≤ 2λΔY = 2λ(1−2Y)Y ≤ λ/4.

Next let w ∈ S. Then F_w = 0, x_w = X − α_w ≥ 0, and G_w is a sum of terms x_w − x_c ≥ 1−λ.
- If w ∉ D, then d(w,v) ≤ 2 and w is not adjacent to v, so w has a neighbour in T. Hence G_w ≥ x_w + Y − λY and H_w ≥ (1+s)x_w + (1−s)(1−λ)Y = B + (1+s)(λX − α_w).
- If w ∈ D, then H_w ≥ 2s(X − α_w) = −p + λX(1+s) − 2sα_w ≥ −p + (1+s)(λX − α_w), as 2s ≤ 1+s.

Finally let w ∈ T. Then G_w = 0, x_w = −Y + β_w, and the terms of F_w are ≥ 1−λ.
- If w ∉ D, then w has a neighbour in S, F_w ≥ X − x_w − λX, and H_w ≥ (1+s)(1−λ)X − (1−s)x_w = B + (1−s)(λY − β_w).
- If w ∈ D, then H_w ≥ −2sY + 2sβ_w = −q + λ(1−s)Y + 2sβ_w ≥ −q + (1−s)(λY − β_w). ∎

## End of the proof of Theorem 1

By (2), Σe_w = (1+s)λX(|S| − 1) + (1−s)λY(|T| − 1). Sum the Claim over all w and subtract Σe_w from (3):

λ(1−λ)[(1+s)X + (1−s)Y] ≥ mB − kλ, that is, λB ≥ mB − kλ.

So (m−λ)(1−λ)(1+sΔ) ≤ kλ ≤ kλ(1+sΔ), which gives (★). ∎

## Proof of Theorem 2

Since D ≠ ∅, g(1) = −k < 0, so f < 1.

*Balanced double brooms attain f.* Take the vector equal to 1 on P, −1 on Q, 1−f on a, −(1−f) on b, 0 on R. At P the equation is f = 1 − (1−f). At a it reads f(1−f) = −kf + |R|(1−f) + 2(1−f), which is g(f) = 0 because m = |R| + 2. So f is an eigenvalue. It is positive since m > 0. Hence λ ≤ f, and λ = f by Theorem 1.

*Conversely* let λ = f. Then 0 < λ < 1 and every inequality above is an equality. From kλ = kλ(1+sΔ) we get Δ = 0, so s = 0 and X = Y = 1/2. Then H_w = F_w + G_w, and H_w equals its bound in the Claim for every w.

- *S∩D.* H_w = G_w ≥ 0, while the bound is −λ/2 + λ/2 − α_w = −α_w. So α_w = 0, x_w = 1/2, and w has no neighbour in T. Symmetrically, w ∈ T∩D has x_w = −1/2 and no neighbour in S.
- *S∖D.* Here G_w = l(x_w + 1/2) − (sum of β over neighbours of w in T) must equal x_w + 1/2 − λ/2. As x_w + 1/2 > 0, this forces l = 1, and the neighbour has β = λ/2. By (2) at most one vertex b ∈ T has β_b = λ/2, and then all other β vanish. The same holds with S and T exchanged.
- Since Σ_Sα = λ/2 > 0, some α_c > 0, so c ∉ D and b exists. As β_b > 0, b ∉ D, so there is a ∈ S with α_a = λ/2, and a ∉ D. The only S-neighbour of b is a. Every vertex of S∖D is adjacent to b, so S∖D = {a}. Likewise T∖D = {b}, and a∼b.
- *D∖(S∪T).* The case j = l = 0 gives H_w = 0 ≠ −λ/2 and the case j,l ≥ 1 gives H_w > 0, so exactly one of j, l is positive. If j ≥ 1, equality forces x_w = 1/2 and a∼w. If l ≥ 1, x_w = −1/2 and b∼w.
- *R := V∖(D∪{a,b}).* Equality forces a∼w and b∼w. Also x_w < 1/2: otherwise x_w = 1/2, and as every neighbour z of w has x_z ≤ 1/2, the equation at w gives λ/2 ≥ (1/2 − x_a) + (1/2 − x_b) = λ/2 + (1 − λ/2), which is false. Similarly x_w > −1/2.

Let P, Q be the vertices of D with x = 1/2 and x = −1/2. Then D = P∪Q. For w ∈ P all neighbours have x ≤ 1/2 and the equation at w reads λ/2 = Σ_{z∼w}(1/2 − x_z). A neighbour in Q would contribute 1 and b would contribute 1 − λ/2, both more than λ/2. For w ∉ S∪T, a∼w is known, contributes exactly λ/2, and so excludes neighbours in R. For w ∈ S∩D, a neighbour r ∈ R would give j ≥ 2 at r, and equality at r then forces x_r = 1/2, which was excluded. So the neighbours of w lie in P∪{a}, and the equation forces a∼w. Hence the only neighbour of P outside P is a, and symmetrically the only neighbour of Q outside Q is b.

Sum the equations over R: λΣ_R x = 2Σ_R x − |R|(x_a + x_b) = 2Σ_R x, so Σ_R x = 0. Add the equations at a and b. The left side is 0 and the right side is −(λ/2)|P| + (λ/2)|Q|, so |P| = |Q| = k. This is a balanced double broom. ∎

## Checks

`check_proof_steps.py` checks (2), (3), the Claim for every vertex and Theorem 1 on all connected graphs with 2 to 7 vertices and on 40,000 random graphs with 6 to 16 vertices (connected ones only). 21,935 of the graphs had λ < 1, where the argument is needed. No step failed. `check_equality.py` checks Theorem 2 on all connected graphs with nonempty D and up to 7 vertices. Separately, [Gausz/behk-conjecture1](https://github.com/Gausz/behk-conjecture1) reports checking Theorem 1 for n ≤ 12 and states Theorem 2 as a conjecture consistent with its data for 8 ≤ n ≤ 12.

These checks support the proof but are not part of it. 
To recheck the Lean file: Lean 4.36.0 with Mathlib v4.36.0, then `lake env lean AlgebraicConnectivity.lean`. The last line prints the axioms used.

## Consequences stated in the source paper

The authors show that Conjecture 1 implies the Laplacian spread inequality λ₂(G) + λ₂(Gᶜ) ≥ 1 and max{λ₂(G), λ₂(Gᶜ)} ≥ 2 − √2. Both were already known by other methods.

## Lean check

File: [AlgebraicConnectivity.lean](AlgebraicConnectivity.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean AlgebraicConnectivity.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** both theorems. `algebraic_connectivity_lower_bound` is Theorem 1. `equality_iff` is Theorem 2: for a connected graph with a vertex of eccentricity at least 3, equality holds exactly for the balanced double brooms, and then the far vertices are P ∪ Q.
- **Assumed:** nothing beyond Mathlib.
- **By hand only:** nothing in the theorems.
