# Wild-matching Ramsey numbers: r_M(C_5, C_t) = t + 1 for every t ≥ 5

**AI-assisted proof (Claude)**

**Source of the problem.** Crawford, Dawkins, Heath, Henderschedt and Schwieder, *Wild-matching Ramsey numbers*, arXiv:2612.40025 (posted 23 Dec 2026).
- **Definition.** Colour a maximum matching M of K_n "wild". Colour every other edge red or blue. r_M(G, H) is the least n such that every such colouring has a copy of G using only red and wild edges, or a copy of H using only blue and wild edges.
- **What the paper proves for cycles.** For t ≥ s ≥ 3 it gives only the lower bound r_M(C_s, C_t) ≥ t + ⌊(s−1)/3⌋ (Theorem 4.1). It determines s = 3 and s = 4. Its Table 1 leaves the rest open.

**Status of each claim.**
- **Proved:** the theorem below for t ≥ 12.
- **Computer-checked:** 5 ≤ t ≤ 12, by SAT.
- **Computed only:** the conjecture at the end. Nothing there is proved.

## Theorem
For every t ≥ 5, r_M(C_5, C_t) = t + 1.

The lower bound is the paper's Theorem 4.1. Below is the upper bound.

**Notation.** Let n = t + 1 and fix a colouring.
- R = red edges ∪ M. B = blue edges ∪ M.
- Assume R has no C_5. We find a C_{n−1} in B.

**Fact 1.** α(B) ≤ 4.
- An independent set of B is a set whose pairs are all red and not wild.
- K_5 contains a C_5, so R has no K_5.

**Lemma 2.** Let n ≥ 12 and let v be any vertex. If B − v has no Hamilton cycle, then some vertex x ≠ v has at most 3 B-neighbours in B − v.

*Proof.*
1. Put G = B − v. Then G has n − 1 vertices, and M − v is a matching in G with at least ⌊n/2⌋ − 1 ≥ 5 edges.
2. G is not Hamiltonian. By the Chvátal–Erdős theorem, κ(G) < α(G) ≤ 4. So some set S with |S| ≤ 3 separates G into nonempty parts X and Y with no G-edge between them.
3. Every pair across X and Y is therefore red and not wild, since wild edges belong to B. In particular, no edge of M crosses between X and Y.
4. **Observation.** If |X| ≥ 3 and |Y| ≥ 2, then X contains no R-edge. Indeed, if x₁x₂ were an R-edge with x₃ ∈ X and y₁, y₂ ∈ Y, then x₁x₂y₁x₃y₂ would be a C_5 in R.
5. **Case: both parts have at least 3 vertices.** By the observation, neither part contains an R-edge, so neither contains an M-edge. Every edge of M − v then meets S, so it has at most 3 edges. This contradicts step 1.
6. **Case: one part has exactly 2 vertices.** The other part has at least n − 6 ≥ 3 vertices, so it contains no M-edge. Then M − v has at most 3 edges meeting S plus 1 edge inside the 2-vertex part, so at most 4. This contradicts step 1.
7. **Case: one part is a single vertex x.** All of x's G-neighbours lie in S, so x has at most 3 of them. ∎

**Proof of the upper bound for n ≥ 13 (t ≥ 12).** Suppose B has no C_{n−1}. Then B − v is non-Hamiltonian for every vertex v.

*Finding two vertices with few blue neighbours.*
1. Apply Lemma 2 with any v. It gives a vertex x₁ with deg_B(x₁) ≤ 4.
2. Apply Lemma 2 with v = x₁. It gives x₂ ≠ x₁ with at most 3 B-neighbours other than x₁.
3. Let b₁ be the set of blue (non-wild) neighbours of x₁, and b₂ the set for x₂. Put
   - a = |b₁ \ {x₂}| ≤ 4,
   - b = |b₂ \ {x₁}| ≤ 3,
   - c = |b₁ ∩ b₂|.
4. Let W be the set of vertices other than x₁ and x₂ that lie in neither b₁ nor b₂. Every w ∈ W is R-adjacent to both x₁ and x₂. Also |W| ≥ n − 2 − a − b + c ≥ n − 9 ≥ 4.

*Using the matching to force a C_5.*
5. **W contains no R-edge.** Suppose w₂z were one. Pick w₁ ∈ W \ {w₂, z}. Then x₁w₁x₂w₂zx₁ is a C_5 in R.
6. **Where the matching partners of W lie.** Let w ∈ W be matched to z, so wz is a wild edge. By step 5, z ∉ W.
   - If z ≠ x₂ and z is R-adjacent to x₁, pick w₁ ∈ W \ {w}. Then x₁w₁x₂wzx₁ is a C_5.
   - The same holds with x₁ and x₂ swapped.
   - So z is x₁, or x₂, or lies in b₁ ∩ b₂. That leaves at most 2 + c possible partners.
7. **Counting.** At most one vertex of K_n is unmatched, and distinct vertices of W have distinct partners. So |W| − 1 ≤ 2 + c.
8. Combining with step 4: n − 3 − a − b + c ≤ 2 + c. Hence n ≤ 5 + a + b ≤ 12. This contradicts n ≥ 13. ∎

**Small cases, 5 ≤ t ≤ 12.** These were checked by a SAT solver; the script is [sat_check.py](sat_check.py).
- The matching {01, 23, …} is fixed. Every maximum matching of K_n is the same up to symmetry.
- The solver adds lazy clauses: it repeatedly finds a monochromatic C_5 or C_t and blocks it.
- For n = t + 1 the result is UNSAT, so no valid colouring exists. Each t took at most 76 seconds.
- **Sanity check.** The script reproduces the paper's values r_M(3,3) = 5, r_M(C_3, C_t) = t and r_M(C_4, C_t) = t + 1.

## Computed data beyond C_5 (not proved)
Values of r_M(C_s, C_t) found by SAT:

| (s, t) | r_M | ⌊(s−1)/3⌋ + t |
|---|---|---|
| (5, 5–12) | t+1 | t+1 |
| (6, 7–10) | t+1 | t+1 |
| (7, 7–10) | t+2 | t+2 |
| (8, 8–10) | t+2 | t+2 |
| (9, 10) | 12 | 12 |
| (6, 6) | 8 | 7 |
| (9, 9) | 12 | 11 |

**Conjecture.** For t > s ≥ 4, r_M(C_s, C_t) = t + ⌊(s−1)/3⌋. In other words, the paper's lower bound is exact. The diagonal t = s exceeds the bound by 1 when 3 divides s.

**Next step.** The method above (Chvátal–Erdős, plus the matching forcing short R-cycles) looks likely to extend to fixed s with t large.

## Prior art
- **Claimed earlier, by a few hours.** H. C. Jung, "Wild-Matching Ramsey Numbers: Conjecture 2.2 for K3, Exact C4 Values, and Long Cycles" ([Zenodo 25630507](https://zenodo.org/records/25630507), 25 December 2026), states both values given here, and the value for every pair of cycles in which one is long enough compared with the other. It was posted on the day this proof was found, some hours earlier. We read the abstract, not the proof. The proof here was found separately and is checked in Lean.
- The source paper lists only the lower bound for s ≥ 5.
- The earlier purple-edge paper (Lesgourgues–Liebenau–Taylor, arXiv:2505.01034) is about cliques.

## Lean check

File: [WildRamsey.lean](WildRamsey.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean WildRamsey.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** the whole theorem. `least5` and `rM_five` say that r_M(C_5, C_t) = t + 1 for every t ≥ 5. Both the lower and the upper bound are proved.
- **Assumed:** nothing beyond Mathlib. The Chvátal–Erdős argument is proved in the file. The small cases, done above with a SAT solver, are proved again with decision trees that Lean's kernel checks.
- **By hand only:** nothing in the theorem. The computed values for longer cycles are not proved.
