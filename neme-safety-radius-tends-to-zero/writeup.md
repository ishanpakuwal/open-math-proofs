# The safety radius of NEME tends to 0

**AI-assisted proof (Claude)**

## The question

V. Moulton, A. Spillner and T. Wu, "UPGMA and the normalized equidistant minimum evolution problem" (arXiv 1704.00497; Theoret. Comput. Sci., 2018, doi 10.1016/j.tcs.2018.01.022), end of the paper:

> "We conjecture that the safety radius of NEME-based tree construction tends to 0 as the number of leaves of the trees tends to infinity."

**Safety radius (Atteson).** A method has safety radius ρ if it returns the topology of T whenever T is an ultrametric (equidistant) tree with minimum edge length μ and ‖D − D\_T‖\_∞ < ρ·μ. For example, UPGMA has radius 1 in this rooted setting, and NJ and BME have radius 1/2.

**NEME score.** By the paper's formula (3)/(4), the NEME score of a binary rooted tree T for a dissimilarity D is

  σ\_D(T) = Σ\_v (1 / (2·|C(u)|·|C(u′)|)) · Σ\_{x∈C(u), y∈C(u′)} D(x, y),

where the sum runs over the branching vertices v (the paper's root ρ has degree 1 and does not appear in formula (1), so each branching vertex, the top one included, counts exactly once), and u, u′ are the children of v. NEME returns a tree of minimum score.

## Result

**Proposition.** For every n ≥ 3 there is an ultrametric tree T with n leaves and minimum edge length μ, and a dissimilarity D with ‖D − D\_T‖\_∞ = δ for any δ > 2(a+b)μ/(a(b+1)) (where a + b = n − 1), such that some other tree T′ has σ\_D(T′) < σ\_D(T). Taking a = ⌈(n−1)/2⌉ shows that the safety radius of NEME is at most 2(n−1)/(a(b+1)) ≤ 8(n−1)/(n−1)² · (1 + o(1)), about 8/n. So it tends to 0, as conjectured.

## Proof

Split the leaves into A (|A| = a), B (|B| = b) and a single leaf c. Let T = ((T\_A, T\_B), c), where T\_A and T\_B are any ultrametric trees on A and B. Their roots are joined at height h₁, and the root of T is at height h₂ = h₁ + μ. Choose all edges of T to have length at least μ; for example, take caterpillars with internal heights μ, 2μ, … . Then D\_T(a, b) = 2h₁, D\_T(·, c) = 2h₂, and inside A and B the distances are those of T\_A and T\_B.

Let T′ = (T\_A, (T\_B, c)). The internal vertices of T\_A and T\_B contribute the same to σ for T and T′. The two remaining vertices give:

- For T: (1/2)·avg\_{A×B} D + (1/2)·avg\_{(A∪B)×{c}} D.
- For T′: (1/2)·avg\_{B×{c}} D + (1/2)·avg\_{A×(B∪{c})} D.

With D = D\_T this gives σ(T) = h₁ + h₂ + (inside) and σ(T′) = h₂ + (b·h₁ + h₂)/(b+1) + (inside). So

  σ\_{D\_T}(T′) − σ\_{D\_T}(T) = μ/(b+1).

Now lower every entry D(x, c) with x ∈ B by δ. The score of T changes only through the root term, by −δ·b/(2(a+b)). The score of T′ changes only through the term of the vertex (T\_B, c), by −δ/2. Hence

  σ\_D(T′) − σ\_D(T) = μ/(b+1) − (δ/2)·a/(a+b),

which is negative as soon as δ > 2(a+b)μ/(a(b+1)). So NEME does not return T, although ‖D − D\_T‖\_∞ = δ. With a ≈ b ≈ n/2, the ratio δ/μ is about 8/n. ∎

## Checks (computed)

`check.py` builds the example for a = b = 10 with exact rational arithmetic:
- σ\_{D\_T}(T′) − σ\_{D\_T}(T) = 1/11, as predicted.
- With δ = 1.01 × 2(a+b)/(a(b+1)) ≈ 0.367 μ, it finds σ\_D(T′) < σ\_D(T).


## Lean proof (complete)

`lean/Neme.lean` (781 lines, sha256 8105dc36…) It compiles against Mathlib with the standard axioms only: no sorry and no native\_decide.

What the file contains:
- Rooted binary trees on leaves in ℕ, and normalized equidistant weightings given by heights of the branching vertices.
- Edge weights are height differences. The edge above the top vertex has weight minus the top height. `formula1`: the length equals the sum of the heights.
- The induced distance is twice the height of the last common ancestor.
- The least-squares objective is taken over pairs of distinct leaves. `lsw_min`: the heights equal to half the average cross distance minimise it.
- `score` is the length at that least-squares weighting. `score_node` is formula (4), proved, not assumed.
- Headline: `Neme.neme_safety_radius_tends_to_zero`. For every ε > 0 there is n₀ such that, for every n ≥ n₀, the following exist:
  - a tree T on the leaves {0,…,n−1}, with a weighting whose minimum edge length is μ > 0 (taken over the edges below branching vertices; the edge above the top vertex is excluded);
  - a non-negative symmetric D with |D − D\_T| < εμ on all pairs of leaves;
  - a tree T′ on the same leaves with different clusters (`clusters T′ ≠ clusters T`) and a strictly smaller score.
- The example is the one above, with caterpillars as T\_A and T\_B, a = ⌊n/2⌋ and δ = min(ε, 1)/2.

## Notes

- This is the rooted analogue of a known phenomenon. Pardi, Guillemot and Gascuel (Bull. Math. Biol. 2010, the paper's reference [35]) show that the safety radius of OLS minimum evolution in the unrooted setting tends to 0, as reported by Gascuel and Steel (arXiv 1411.4106). Gascuel–McKenzie (J. Classif. 2004) was not read.
- The journal version (Theoret. Comput. Sci. 721, 2018) could not be opened, so its wording of the conjecture is unchecked; the quote is from arXiv.
- The proof uses the paper's closed formula (3)/(4) for the score; that formula is the paper's own, derived from the least-squares edge weighting.
- No earlier answer found. Searched: GitHub issues, READMEs and code by arXiv id; "safety radius" READMEs; collections of AI-written results; the 18 OpenAlex citers of the journal version (all applied uses of UPGMA); and an OpenAlex title search for "safety radius".
- Only the upper bound O(1/n) is shown. The exact rate is open.
