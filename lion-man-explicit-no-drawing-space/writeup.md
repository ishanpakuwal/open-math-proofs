# An explicit space where neither player has a drawing strategy in "race to a point"

**AI-assisted proof (Claude)**

**Source.** B. Bollobás, I. Leader, M. Walters, *Lion and man — can both win?*, arXiv:0909.2524 (v1, 2009); Israel J. Math. 189 (2012) 267–286 (OpenAlex W2105454433).

**The question.** In Section 4 the authors build a metric space in which, for the game "race to a point", neither player has even a drawing strategy. Their construction needs two sets A, B ⊂ (0,1), which they build by a transfinite well-ordering of all continuous functions. After the proof they write: "It would be interesting to know whether there is an explicit construction (meaning without use of the Axiom of Choice or similar) of such an example." Section 5 repeats it as a question: "Is there an 'explicit' (constructive) example of a metric space in which, for race to a point, neither player has a drawing strategy? In particular, can this happen for a Borel subset of a Euclidean space?"

**Answer.** Yes to both. The sets can be taken co-countable and written down outright, with no choice. The resulting space is a G_δ (so Borel) subset of the plane. Their two-lions-versus-one-man space (neither side has a winning strategy) also becomes explicit if X is replaced by its abstract version, with disjoint spokes and the path metric (see below). That space is not a subset of the plane.

## The sets

For m ≥ 2 put ε_m = 1/(8m²). Let

- S = { 1/m : m ≥ 2 } ∪ { 1/m + ε_m/n : m ≥ 2, n ≥ 1 },
- T = { 1/m : m ≥ 2 } ∪ { 1/m − ε_m/n : m ≥ 2, n ≥ 1 },

and A = (0,1) \ S, B = (0,1) \ T.

Each cluster lies within ε_m of 1/m, and 2ε_m < 1/(m(m+1)), so clusters for different m are disjoint and far apart. Hence:

- (S1) every point 1/m of S is a limit of points of S from the **right**;
- (S2) no point of S is a limit of points of S from the **left**. (The points 1/m + ε_m/n are isolated, and the nearest points of S to the left of 1/m lie in [1/(m+1), 1/(m+1)+ε_{m+1}].)
- (T1) every point 1/m of T is a limit of points of T from the **left**;
- (T2) no point of T is a limit of points of T from the **right**. (The nearest points of T to the right of 1/m lie in the cluster of 1/(m−1), which starts at 1/(m−1) − ε_{m−1} > 1/m, because 8(m−1) > m.)

What the paper needs (their proof of the theorem in Section 4): for no t₀ > 0 is there a continuous f : [0,t₀] → [0,t₀] with f(0) = 0 and f(B) ⊂ A, and for no t₀ > 0 is there such an f with f(A) ⊂ B. Here f(B) means the image of B ∩ [0,t₀]. We prove more: the codomain may be all of [0,1] (Player A's angle lies in [0,1]).

## Theorem

Let t₀ > 0 and let f : [0,t₀] → [0,1] be continuous with f(0) = 0.
(a) If f(x) ∈ A for every x ∈ B ∩ (0,t₀], we get a contradiction.
(b) If f(x) ∈ B for every x ∈ A ∩ (0,t₀], we get a contradiction.

**Proof of (a).** Since 0 ∉ A, the hypothesis says: for x ∈ (0,t₀], if f(x) ∈ S ∪ {0} then x ∈ T. (★)

B ∩ (0,t₀] is non-empty (T is countable), and f is non-zero there, so s = max f > 0. Pick m with q = 1/m < s, and x* with f(x*) = s. The set {x ∈ [0,x*] : f(x) = q} is closed and non-empty (intermediate value theorem, f(0) = 0 < q < s). Let c be its largest element. Then c > 0, f(c) = q and f > q on (c, x*].

By (★), c ∈ T, because q ∈ S. For n large, q_n = q + ε_m/n lies in (q, s) and in S. Let x_n be the least x ∈ [c, x*] with f(x) = q_n. It exists by the intermediate value theorem, and x_n > c. Any limit point y of (x_n) has f(y) = q and y ∈ [c, x*], so y = c. Thus x_n → c from the right. By (★), every x_n is in T. So c ∈ T is a limit of points of T from the right, contradicting (T2).

**Proof of (b).** Now for x ∈ (0,t₀], if f(x) ∈ T ∪ {0} then x ∈ S. Again s = max f > 0. Pick q = 1/m < s and let d be the least x with f(x) = q. Then d > 0, f < q on [0,d), and d ∈ S. For n large, q_n = q − ε_m/n ∈ (0,q) ∩ T. Let x_n be the largest x ∈ [0,d] with f(x) = q_n. Then x_n < d and x_n → d (a limit point y has f(y) = q and y ≤ d, so y = d). Every x_n is in S. So d ∈ S is a limit of points of S from the left, contradicting (S2). ∎

## The space

Following the paper, X ⊂ ℂ is the union of the two arcs {e^{it} : 0 ≤ t ≤ 1} and {−e^{it} : 0 ≤ t ≤ 1} with the radii from e^{ia} (a ∈ A) and from −e^{ib} (b ∈ B) to the origin. Player A starts at 1, Player B at −1, and the target is 0.

X is Borel. Take the closed set made of the two arcs and the two closed sectors {re^{it}}, {−re^{it}} (0 ≤ r ≤ 1, 0 ≤ t ≤ 1). Remove the countably many half-open radii {re^{is} : 0 < r < 1} for s ∈ S ∪ {0,1}, and the matching ones for T ∪ {0,1} on the other side. Each removed radius is F_σ, so X is a G_δ set.

Because A and B contain intervals, X contains solid sectors, not only thin spokes. The paper's argument still goes through, with one change: instead of "the last time Player A is on the circle", take **any** t₀ with 0 < t₀ < min(1, b).

- For t ≤ t₀ < 1, Player A is at distance at least 1 − t > 0 from the origin. So A's polar angle f(t) is defined and continuous on [0,t₀], with f(0) = 0.
- Suppose that at some t ∈ B ∩ (0,t₀], Player A is not on or at the end of one of his spokes, i.e. f(t) ∉ A. Then A is on the arc at an angle θ ∉ A, and every path from e^{iθ} to 0 in X has length > 1, since the straight radius is missing. So B's path "run round the arc until t, then straight down" arrives at t + 1, strictly first.
- So a drawing strategy for A gives a continuous f with f(0) = 0 and f(t) ∈ A for all t ∈ B ∩ (0,t₀]. The Theorem rules this out. (The bound f(t) ≤ t₀, which can fail when chords are available inside a sector, is never used.)

The same holds with the players swapped. So neither player has a drawing strategy in X.

**Two lions against one man (by hand, not in Lean).** The paper's space Y adds to X an infinite ray at 0 and a unit segment from −2 to −1. Its proof that the man has no winning strategy keeps one lion at the origin and lets the other lion "trap the man on a spoke". In the planar X, with solid sectors, a single chasing lion need not succeed. So for Y we use the *abstract* version of X instead: the same A and B, the two arcs, and for each a ∈ A (resp. b ∈ B) a separate unit segment from the arc point to a common origin. The segments meet only at the origin, and the space carries the path metric. This space is explicit, but it is not a subset of the plane.

- The race argument above is unchanged: on Y \ {0}, the "angle" (the base point of the current spoke or arc point) is continuous and constant along each spoke.
- Lions have no winning strategy. As in the paper, the man reaches the origin first against any lion strategy and then escapes along the ray.
- The man has no winning strategy. Given a man strategy, the lion starting at −1 reaches the origin strictly before the man (the race result with roles swapped) and stays there. The man's region is then the A-side comb minus the origin: an ℝ-tree of diameter at most 3. The second lion goes through the origin onto this tree and always runs along the geodesic towards the man. In an ℝ-tree the man stays in the component of the tree minus the lion that the lion is heading into, so the lion's path is a geodesic and has length at most 3. The man is therefore caught. This step is at the same level of detail as the paper's.

## Remarks

- The paper's sets exist only by transfinite recursion. Here the obstruction is one-sided accumulation: S has right-limits but no left-limits, T the reverse. A continuous map with f(0) = 0 sends right-limits of S back to right-limits of T, and left-limits to left-limits.
- The companion question in Section 5 ("Is there a proof of Lemma aa that does not use Zorn's Lemma?") is not addressed.

## Lean (complete for the race game on the planar X)

The file lean/LionManRace.lean (759 lines) checks with Lean 4.36.0 and Mathlib v4.36.0. It uses only the standard axioms (propext, Classical.choice, Quot.sound) and contains no sorry.

- **`LionMan.neither_player_draws`**: in the race to the origin on X, where one player starts at 1 and the other at −1, neither player has a drawing strategy.
- **`LionMan.X_measurable`**: X is a Borel (measurable) subset of ℂ.
- **Definitions, as formalized:**
  - `side U` is {0} together with the points r·e^{ia} for 0 < r ≤ 1 and 0 ≤ a ≤ 1, with r = 1 or a ∈ U.
  - `X = side A ∪ −side B`, where A = (0,1) \ S and B = (0,1) \ T, and S, T are defined literally as above.
  - A valid path is p : ℝ → ℂ with the given start point, p(t) ∈ X for all t ≥ 0, and ‖p(s) − p(t)‖ ≤ |s − t| (Euclidean metric).
  - A drawing strategy σ sends each valid opponent path to a valid path of one's own, with no lookahead: if two opponent paths agree on [0,t], the answers agree on [0,t]. Whenever the opponent path hits 0 at time s, the answer hits 0 at some time s' ≤ s.
  - Letting the strategy see the opponent on the closed interval [0,t] only helps it, so this is, if anything, a stronger impossibility statement than the paper's.
- **Proof route:**
  - The key lemma is `no_map_B_to_A` / `no_map_A_to_B`.
  - The opponent test paths run round the arc and then go straight down the radius at a time x ∈ B (or A).
  - Because there is no lookahead, the answer at time x is the same as the answer to the plain arc run.
  - Before time 1 a path from 1 stays in the half-plane Re > 0 (intermediate value theorem), so its argument is continuous.
  - If the argument is not in A, the player is on the arc. A 1-Lipschitz path that reaches 0 from there in time 1 must pass through the midpoint of the radius (equality in the triangle inequality). That point is not in X.
  - The second player's case follows from the first by the reflection z ↦ −z (`swap_strategy`).
- **Not in Lean:** the two-lions space (by hand, above).

## Claims search (1 Jan 2027)

- OpenAlex title search "lion and man" (207 works).
- All 32 OpenAlex citers of W2105454433 by title. Read 1703.01480 ("Lion and man in non-metric spaces", an Axiom of Choice theme): it does not treat this question.
- GitHub issue and code search. Code search for "drawing strategy" in blakestone-x/math and for Bollobás/Lion in isitsolved/journal found nothing. senamakel/math-superagent only summarises the paper.
- Z. He's index.csv (lion, pursuit, race, drawing strategy): nothing.
- Web search on the question's wording: nothing.
- Not read: the journal text of the Israel J. Math. version (arXiv has only v1, and no copy of the published text could be obtained). Also checked: Abel et al., *Escaping an infinitude of lions* (arXiv 2012.11181), which cites the paper but does not treat this question.
