# Alternating projections can be strictly slower than Dykstra's algorithm, with the same limit

**AI-assisted proof (Claude)**

**Source.** H. H. Bauschke, R. S. Burachik, D. B. Herman, C. Y. Kaya, "On Dykstra's algorithm: finite convergence, stalling, and the method of alternating projections", Optim. Lett. 14 (2020), arXiv 2001.06747, Sec. 5. They ask: "If MAP and Dykstra's algorithm yield the same limit, is it true that the convergence of MAP is never slower than Dykstra?"

**Answer: no, in the asymptotic rate, with the errors' ratio unbounded.** In this example both methods converge to P_{A∩B}(z), and MAP has a strictly worse asymptotic linear rate. Its error is larger than Dykstra's by a factor that grows geometrically.

**Example (R², exact rational).**
- A = {x : n1·x ≤ 0, n2·x ≤ 0}, with n1 = (−1, 2) and n2 = (4, −3). This is a wedge with vertex 0.
- B = ℝu, with u = (−2, −5). This is a line through 0.
- Start z = (−7/2, 3).
- n1·u = −8 and n2·u = 7, and the opposite signs for −u, so neither u nor −u lies in A. Hence A∩B = {0} = P_{A∩B}(z), and any convergent method that stays feasible in the limit has limit 0.
- The iterations follow the paper's conventions. MAP: b_0 = z, then b_{n+1} = P_B P_A b_n. Dykstra: b_0 = z and p_0 = q_0 = 0; then a_{n+1} = P_A(b_n + p_n), p_{n+1} = b_n + p_n − a_{n+1}, b_{n+1} = P_B(a_{n+1} + q_n), q_{n+1} = a_{n+1} + q_n − b_{n+1}.

Let E1 = {n1·x = 0} ∩ A and E2 = {n2·x = 0} ∩ A be the two edges. Let ρ1 = cos²∠(E1, u) = 81/145 ≈ 0.559 and ρ2 = cos²∠(E2, u) = 676/725 ≈ 0.932. Both projections of u onto the edge lines fall on the edge rays of A (checked).

**MAP.** The first cycle gives b = c_0 u with c_0 = 36/145. For c > 0, the point cu violates only n2 (n2·cu = 7c > 0, n1·cu = −8c < 0). Its foot on the line n2·x = 0 lies on the ray E2, so P_A(cu) = c·proj_{E2}u and P_B P_A(cu) = ρ2·cu. Hence the MAP error is ‖b_n‖ = (36/145)·ρ2^{n−1}·‖u‖ for n ≥ 1, exactly.

**Dykstra.** After the first cycle the state is b = c u with c = 36/145, and p = λ n1 with λ = 19/10. The correction q is always ⊥ u, so P_B(a + q) = P_B(a). Suppose the state is (c u, λ n1) with c > 0 and λ ≥ (8/5)c/(1−ρ1). Then:
- x = cu + λn1 = c·proj_{E1}u + (λ − (8/5)c)·n1. The coefficient on n1 is ≥ 0, and the foot lies on the edge ray E1. So P_A(x) = c·proj_{E1}u.
- Hence p' = (λ − 8c/5)·n1 and b' = P_B(c·proj_{E1}u) = ρ1·cu.
- The invariant persists: λ − 8c/5 ≥ (8/5)c(1/(1−ρ1) − 1) = (8/5)(ρ1 c)/(1−ρ1).
- It holds after the first cycle: 19/10 ≥ (8/5)(36/145)(145/64) = 9/10.
- So ‖b_n‖ = (36/145)·ρ1^{n−1}·‖u‖ for n ≥ 1, exactly.

Thus ‖b_n^MAP‖ / ‖b_n^Dykstra‖ = (ρ2/ρ1)^{n−1} = (98020/58725)^{n−1} ≈ 1.669^{n−1} → ∞. Both limits are 0 = P_{A∩B}(z).

**Why it happens.** MAP's iterates on the line violate the n2 constraint, so they always project onto E2, the edge closer to parallel with B. Dykstra's accumulated correction p (a multiple of n1, fed by the first projection of z onto E1) keeps pushing its points into E1's normal region. So Dykstra keeps using the edge that makes a larger angle with B.

**Checks.** [scripts/dx3.py](scripts/dx3.py) (with the helpers in [scripts/dx.py](scripts/dx.py)) runs both methods in exact rational arithmetic. It confirms the closed forms (Dykstra ratio 81/145, MAP ratio 676/725) and the invariant for the first cycles. The proof above covers all n.

**Lean.** [lean/DykstraMAP.lean](lean/DykstraMAP.lean) (316 lines, Lean 4 with Mathlib; axioms propext, Classical.choice, Quot.sound) is complete for the claims above.
- The plane is ℝ×ℝ with the Euclidean inner product written out. The projections are not assumed: each step only has to return a nearest point (`IsProj`), and uniqueness follows from convexity by the midpoint argument.
- `map_closed`: b_{n+1} = (36/145)(676/725)^n u for every MAP run.
- `dykstra_closed`: b_{n+1} = (36/145)(81/145)^n u, p_{n+1} = (1 + (9/10)(81/145)^n) n1 and q_{n+1} ⊥ u, for every Dykstra run.
- `proj_inter`: 0 is the projection of z onto A∩B.
- `main`: both error sequences tend to 0, the ratio of the errors equals (ρ2/ρ1)^n exactly, and it tends to ∞.
- `map_exists` and `dykstra_exists` build explicit runs, so the hypotheses are satisfiable.

**Notes.**
- In the paper's own line-and-box setting, 200k random float trials showed no case where MAP was slower, consistent with their remark.
- Related and earlier: the GitHub repository omar7550/ml-optimization-frontiers (folder dykstra-exact-pep-frontiers, 7 Dec 2026, Theorem 3(c.1)) gives a family of three halfspaces in the plane where both methods converge to the same point and Dykstra beats cyclic MAP by an unbounded factor. Those runs project onto three sets in turn, and grouping two of the halfspaces into one set changes the projection, so they do not answer the two-set question asked by Bauschke et al. (the same repository's two-halfspace example, Theorem 3(b), has different limits). That repository lists 2001.06747 as prior art without addressing this question.
- Rates of polyhedral Dykstra are governed by active faces (F. Deutsch and H. Hundal, 1994), so the phenomenon may be unsurprising to specialists.
- Earlier claims: none found. Searched: the 13 works citing the paper (OpenAlex; arXiv 2511.18132, 2301.03026, 2310.11407 and 2601.07002 text-searched), the authors' later papers, web searches of the question's wording, GitHub issue, code and README searches, indexes of AI-written preprints and results, and DataCite (Zenodo).
