# Wild-matching Ramsey numbers: r_M(C_6, C_t) = t + 1 for every t ≥ 7

**AI-assisted proof (Claude)**

This is a companion to [C5_vs_Ct.md](C5_vs_Ct.md), which has the definitions and the source (arXiv:2612.40025). There, the paper's Theorem 4.1 gives r_M(C_6, C_t) ≥ t + 1 for t ≥ 6. The diagonal case t = 6 is different: SAT gives r_M(C_6, C_6) = 8.

**Status:**
- **Proved by hand** for t ≥ 13.
- **SAT-checked** for 7 ≤ t ≤ 12, with output in [sat_output_C6.txt](sat_output_C6.txt). Each run finds a valid colouring on n = t vertices and none on n = t + 1. The t = 12 run took 414 s.
- **Review:** a second Claude re-checked the proof and re-ran the SAT check for t = 7–11. The C5 proof was also re-checked by a second Claude.

**Setup.** Let n = t + 1. R is the set of red and wild edges, and B the set of blue and wild edges. Assume R has no C_6; we find a C_{n−1} in B.

## Three facts used throughout
**(F1)** α(B) ≤ 5. An independent set of B is a red clique, and K_6 contains a C_6.

**(F2)** Let Q be a red K_5. Then every vertex u outside Q has at most one R-neighbour in Q. If u had two, q₁ and q₂, then u q₁ q₃ q₄ q₅ q₂ u would be a C_6.

**(F3)** Suppose every pair between disjoint sets X and Y is red. Then:
- If |X| ≥ 3 and |Y| ≥ 3, there is a C_6, inside K_{3,3}.
- If X = {x₁, x₂} and |Y| ≥ 4, then R[Y] has at most one edge. Two disjoint edges y₁y₂ and y₃y₄ would give the C_6 x₁y₁y₂x₂y₃y₄x₁. A path y₁y₂y₃ would give the C_6 x₁y₁y₂y₃x₂y₄x₁.

## Lemma (n ≥ 14)
For every vertex v, if B − v is not Hamiltonian, some x ≠ v has at most 4 neighbours in B − v.

*Proof.* Let G = B − v. The matching M − v has at least ⌊n/2⌋ − 1 ≥ 6 edges.

By Chvátal–Erdős and F1, some set S with |S| ≤ 4 separates G into parts X and Y. Every pair across X and Y is red and not wild, so no M-edge crosses. By F3, the smaller part has at most 2 vertices. If it has 1 vertex, that vertex is the x we want. So suppose X = {x₁, x₂}. Then |Y| ≥ n − 7 ≥ 7, and by F3 at most one M-edge lies inside Y. We bound the remaining M-edges in two cases.

- **Case |S| ≤ 3.** At most 3 M-edges meet S and at most 1 lies inside X. So |M − v| ≤ 3 + 1 + 1 = 5, a contradiction.

- **Case |S| = 4.** Then α(G) = 5, so G has a red K_5, call it Q.
  1. Locate Q. If x₁ and x₂ were both in Q, any y ∈ Y \ Q would have two R-neighbours in Q, contradicting F2. So |Q ∩ X| ≤ 1. For the same reason, using whichever of x₁, x₂ lies outside Q, we get |Q ∩ Y| ≤ 1. Hence |Q ∩ S| ≥ 3.
  2. Two vertices s, s' ∈ Q ∩ S cannot both have their M-partners p, p' in Y. Otherwise let q be a third vertex of Q ∩ S, which exists because |Q ∩ S| ≥ 3. Then q differs from x₁, p and p', since p, p' ∈ Y. So s p x₁ p' s' q s is a C_6. So at most |S \ Q| + 1 ≤ 2 M-edges join S to Y.
  3. Count the M-edges meeting S ∪ X, a set of 6 vertices. Let e_{SY} be the number joining S to Y. The others lie within S ∪ X and use the 6 − e_{SY} vertices left, so there are at most (6 − e_{SY})/2 of them. The total is at most e_{SY} + (6 − e_{SY})/2 = 3 + e_{SY}/2 ≤ 4.
  4. Adding the one M-edge inside Y gives |M − v| ≤ 5, a contradiction. ∎

## Proof for n ≥ 14
Suppose B has no C_{n−1}.

**Two vertices with few blue neighbours.** Apply the Lemma twice, as in the C5 proof:
- once with any v, giving x₁ with deg_B(x₁) ≤ 5;
- then with v = x₁, giving x₂ with at most 4 B-neighbours besides x₁.

Define b₁, b₂, a, b and c as before: b₁ and b₂ are the non-wild blue neighbourhoods, a = |b₁ \ {x₂}|, b = |b₂ \ {x₁}| and c = |b₁ ∩ b₂|. The wild partner of a matched vertex is a B-neighbour but not in b₁ or b₂. So:
- If x₁ and x₂ are both matched, and not to each other: a ≤ 4 and b ≤ 3.
- In every other case: a + b ≤ 8.

Let W be the set of common R-neighbours of x₁ and x₂, apart from x₁ and x₂ themselves. Then |W| ≥ n − 2 − a − b + c ≥ 4.

**Restrictions inside W.**
1. R[W] has at most one edge. Two disjoint edges w₁w₂ and w₃w₄ give the C_6 x₁w₁w₂x₂w₃w₄. A path w₂w₃w₄ gives the C_6 x₁w₁x₂w₂w₃w₄.
2. Call a vertex w ∈ W *special* if its partner z is outside W ∪ {x₁, x₂} and is R-adjacent to x₁ or to x₂. There is at most one special vertex. Two special vertices w, w' with partners z, z' give a C_6: x₁ z w x₂ w' z' x₁ if both partners are R-adjacent to x₁, and x₁ z w x₂ z' w' x₁ in the mixed case.
3. A special vertex and an M-edge w₂w₃ inside W cannot both occur, since x₁ z w x₂ w₂ w₃ x₁ would be a C_6.
4. So, apart from at most 2 vertices covered by 2 and 3, the partners of matched vertices of W lie in {x₁, x₂} ∪ (b₁ ∩ b₂).

Let u be the number of unmatched vertices in W. Then |W| ≤ u + 2 + 2 + c.

**Counting.**
- **Case: x₁ and x₂ matched, not to each other.** Then n ≤ 6 + a + b + u ≤ 13 + u. For even n there is no unmatched vertex, so n ≤ 13. For odd n, n ≤ 14. Either way this contradicts n ≥ 14 (n odd means n ≥ 15).
- **Case: x₁ and x₂ matched to each other.** Then no vertex of W has partner x₁ or x₂, so |W| ≤ u + 2 + c, giving n ≤ 4 + 8 + 1 = 13.
- **Case: one of x₁, x₂ unmatched.** Then u = 0 and only the other one can be a partner, so |W| ≤ 3 + c, giving n ≤ 13. ∎

## Where this leaves the conjecture
Proved so far: r_M(C_5, C_t) = t + 1 for t ≥ 5, and r_M(C_6, C_t) = t + 1 for t ≥ 7.

Next case: s = 7, where the bound is t + 2. The single low-degree vertex is replaced by a pair, so the extremal colouring needs |A| = 2. A proof would need a new idea: B minus *two* vertices must be Hamiltonian, and that does not come out of this argument directly.

## Earlier claims

**Claimed earlier, by a few hours.** H. C. Jung, "Wild-Matching Ramsey Numbers: Conjecture 2.2 for K3, Exact C4 Values, and Long Cycles" ([Zenodo 25630507](https://zenodo.org/records/25630507), 25 December 2026), states both values given here, and the value for every pair of cycles in which one is long enough compared with the other. It was posted on the day this proof was found, some hours earlier. We read the abstract, not the proof. The proof here was found separately and is checked in Lean.

## Lean check

File: [WildRamsey.lean](WildRamsey.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean WildRamsey.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** the whole theorem. `least6` and `rM_six` say that r_M(C_6, C_t) = t + 1 for every t ≥ 7. Both the lower and the upper bound are proved.
- **Assumed:** nothing beyond Mathlib. The Chvátal–Erdős argument is proved in the file. The small cases, done above with a SAT solver, are proved again with decision trees that Lean's kernel checks.
- **By hand only:** nothing in the theorem. The computed values for longer cycles are not proved.
