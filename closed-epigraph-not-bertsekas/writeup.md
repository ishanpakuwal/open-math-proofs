# The closed epigraph condition does not imply the Bertsekas constraint qualification

**AI-assisted proof (Claude)**

**Source.** J. M. Borwein, R. S. Burachik, L. Yao, "Conditions for zero duality gap in convex programming", arXiv 1211.4953 (J. Nonlinear Convex Anal. 2014). The paper ends: "Our study has motivated the following open questions. (i) Does the Closed Epigraph Condition imply Bertsekas Constraint Qualification?"

In finite dimensions, for proper lsc convex f_1, ..., f_m on X:
- (2) **Bertsekas CQ:** for every x in the intersection of the domains and every ε > 0, ∂_ε f_1(x) + ... + ∂_ε f_m(x) is weak* closed.
- (3) **Closed epigraph condition (CEC):** epi f_1* + ... + epi f_m* is weak* closed.

**The quantifiers.** Their condition (2) is stated as a more general form of Burachik–Majeed's (1), which asks for closedness "for every x ∈ C ∩ ⋂ dom g_i". Corollary 3.4 states the two-function case as "for every x ∈ dom f ∩ dom g and ε > 0, ∂_ε f(x) + ∂_ε g(x) is weak∗ closed". So the condition is required at every common point and every ε > 0, and failing at one pair (x, ε) is enough. In our example it fails exactly at ε = 1: for ε < 1 and for ε > 1 the sums at 0 are closed.

**The paper's remark about the other direction.** Section 1 says: "Condition (3) does not imply (2). This was recently shown in [14, Example 3.1], in which (2) (and hence zero duality gap) holds, while (3) does not." The example described there (also their Example 3.6) satisfies (2) but not (3), so it shows that (2) does not imply (3). It says nothing about whether (3) implies (2). The concluding question (i) asks exactly that, and below the answer is no.

**Answer: no.** Here is an example in R² with m = 2.

## Example

Write u = (a, b) in R². Define two closed proper convex functions:

- Φ(a,b) = 2b + max(e^{−a}, |b|) if b ≥ −1, and +∞ otherwise;
- Ψ(a,b) = b if b ≥ −1, and +∞ otherwise.

Both are convex: Φ is a linear term, plus a maximum of convex functions, plus an indicator. Both are continuous on a closed domain, so both are lsc.

Set f_1 := Φ* and f_2 := Ψ*. Then f_1* = Φ and f_2* = Ψ. Also inf Φ = Φ(0, −1) = −1 and inf Ψ = −1, so f_1(0) = f_2(0) = 1, and x = 0 lies in dom f_1 ∩ dom f_2.

**ε-subdifferentials at 0 with ε = 1.** By definition u ∈ ∂_ε f(0) iff f(0) + f*(u) ≤ ε. So:

- ∂_1 f_2(0) = {Ψ ≤ 0} = R × [−1, 0].
- ∂_1 f_1(0) = {Φ ≤ 0}.
  - If b = 0, then Φ = e^{−a} > 0, so b = 0 is excluded.
  - For −1 ≤ b < 0, Φ ≤ 0 iff max(e^{−a}, −b) ≤ −2b iff e^{−a} ≤ 2|b|.
  - So ∂_1 f_1(0) = {(a,b) : −1 ≤ b < 0, a ≥ −ln(2|b|)}.

**The sum is not closed.** Since a is free in the second set, ∂_1 f_1(0) + ∂_1 f_2(0) = R × [−2, 0). Take the points (n, −1/n) + (−n, 0), which tend to (0, 0). The limit (0, 0) is not in the sum, since that would need b_1 < 0 and b_2 = −b_1 > 0. So (2) fails.

**The epigraph sum is closed.** Let E = epi Φ + epi Ψ.

- Ψ does not depend on a, so E = R × E', where E' = {(w, r) : there are b_1, b_2 ≥ −1 with b_1 + b_2 = w, and some a with Φ(a, b_1) + b_2 ≤ r}.
- For fixed b_1, inf_a Φ(a, b_1) = 2b_1 + |b_1|. The infimum is attained when b_1 ≠ 0 (take e^{−a} ≤ |b_1|).
- Hence inf_a Φ(a,b_1) + (w − b_1) = w + 2 max(b_1, 0) ≥ w.
- Equality holds at b_1 = −1, b_2 = w + 1. This choice is feasible whenever w ≥ −2, and there the infimum is attained (e.g. a = 0).
- So E' = {(w, r) : w ≥ −2, r ≥ w}, which is closed, and E = R × E' is closed. Hence (3) holds.

So CEC holds, and Bertsekas's condition fails at x = 0, ε = 1. ∎

## Lean (complete)

ClosedEpigraph.lean is 367 lines, using Lean 4.36.0 and Mathlib v4.36.0. It has no sorry. `CEC.main` uses only the axioms propext, Classical.choice and Quot.sound.

**Setting.** The plane is ℝ × ℝ with the pairing ⟨u, y⟩ = u₁y₁ + u₂y₂. Functions take values in EReal. The conjugate is `conj f u = ⨆ y, ⟨u,y⟩ − f y`. The epigraph is `{(u, r) | g u ≤ r}`. The ε-subdifferential is `{u | ∀ y, f x + (⟨u, y − x⟩ − ε) ≤ f y}`. Every one of these is defined from the function itself.

**Definitions.** f1 := conj Φ and f2 := conj Ψ.

**What `CEC.main` proves.**
- f1 and f2 never take the value −∞, and f1(0) = f2(0) = 1, so both are proper and 0 is in both domains.
- epi f1 and epi f2 are closed and convex.
- epi (conj f1) + epi (conj f2) is closed. This is the closed epigraph condition, and Lean shows the set equals {p | −2 ≤ p.1.2 ≤ p.2}.
- subdiff 1 f1 0 + subdiff 1 f2 0 is not closed.

**Nothing is assumed about biconjugates.** The proof uses only the inequality conj (conj g) ≤ g, which holds for every g and is proved in the file. Every other fact about f_i* comes from explicit test points y: (0, 1), (0, −s) and (−e^{−a}, 2). The equality f_i* = Φ or Ψ is true, but the theorem never needs it.

## Remarks

- **Why the example works.** CEC makes the convolution f_1* □ f_2* exact, and it gives ∂_ε(f_1+f_2)(x) as the union of ∂_{ε_1}f_1(x) + ∂_{ε_2}f_2(x) over ε_1 + ε_2 = ε. That is a closed set. The Bertsekas sum uses the same ε for each function, so it lies between ∂_ε(f_1+f_2)(x) and ∂_{2ε}(f_1+f_2)(x), and nothing forces it to be closed.
  - In the example, the missing boundary point (0, 0) of the ε = 1 sum is reached in E with costs (0, 0) = (0, −1) + (0, 1). This split uses 0 of the budget on the second function and 2 on the first, so it is not an ε-split.
- **Interiority must fail.** In finite dimensions, ri dom f_1 ∩ ri dom f_2 ≠ ∅ implies (2), which is their arrow (6) ⇒ (2). Here the domains are not computed explicitly, but they must violate that interiority condition.
- **Check.** check.py tests the formula for E' and the level sets on grids (floating point). The proof above is the argument.

## Earlier claims searched (31 Dec 2026)
- **GitHub code search:** the arXiv id, "closed epigraph condition" with Bertsekas, "Bertsekas constraint qualification", and "Burachik" in isitsolved/journal. No relevant hits.
- **GitHub issues:** no relevant hits.
- **READMEs:** omar7550, 12fn, MathNotSlop and the repo of these results. Nothing found.
- **OpenAlex:** only one citer of the arXiv record (Borwein, Applications of convex analysis within mathematics, 2013).
- **Web search of the wording:** found Grad's 2016 survey (Frontiers), which does not settle the question, and arXiv 1910.08156, which never mentions Bertsekas or CEC.
- **Not found:** the journal version has no separate OpenAlex record, so its citers could not be listed. An OpenAlex search by authors and title found only the arXiv record and unrelated papers.
