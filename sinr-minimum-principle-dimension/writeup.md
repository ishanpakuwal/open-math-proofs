# The minimum principle of SINR holds exactly when α ≥ d − 2: every exponent in the plane, and failure of the free-space case in dimension 5 and up

**AI-assisted proof (Claude)**

**Lean status:** Full for the weak form of the "if and only if" (α ≥ d − 2), for the strong form on both sides of the threshold, and for the no-free-hole corollary; the strong form at α = d − 2 is by hand.

## Source

E. Kantor, Z. Lotker, M. Parter, D. Peleg, "The Minimum Principle of SINR: A Useful Discretization Tool for Wireless Communication", FOCS 2015, pp. 330-349 (camera-ready copy on M. Parter's Weizmann page); journal version in ACM Transactions on Algorithms 19(1), 2023 (doi 10.1145/3477144, not read).

A network is A = ⟨d, S, ψ, N, β, α⟩: stations s\_1, ..., s\_n in R^d, powers ψ\_j > 0, noise N ≥ 0, path-loss exponent α. The SINR of station i at a point p is

SINR\_i(p) = ψ\_i |s\_i − p|^(−α) / (Σ\_{j≠i} ψ\_j |s\_j − p|^(−α) + N).

The strong minimum principle says: on every bounded domain D whose closure contains no station, every interior value of SINR\_i is larger than the minimum over the boundary.

- Theorem 3.1 of the paper states the strong minimum principle "for every network A = ⟨d, S, ψ, N, β, α = 2⟩", with d unrestricted; a closing note of Section III treats general dimension d > 2 by induction on d.
- The introduction says that extending the result to other values of α "remains a challenging open problem", and a footnote in Section III calls the extension of its key averaging lemma the main barrier.

## Results

The full picture: **for α > 0, the minimum principle holds for every network in R^d if and only if α ≥ d − 2.**

**Theorem A (α > d − 2, strong form; Lean).** For every network in R^d with α > d − 2, positive powers, N ≥ 0, distinct stations and at least one source of interference (N > 0 or a second station), every station satisfies the strong minimum principle. In the plane this covers **every** α > 0, which answers the paper's open question for d = 2 (and also for d = 1). For α = 2 it covers d ≤ 3.

**Theorem B (α = d − 2, weak form; Lean).** Under the same hypotheses with α = d − 2 (more generally α ≥ d − 2), the weak minimum principle holds. The strong form at α = d − 2 is proved by hand only: 1/SINR is then harmonic in inverted coordinates, and the classical strong maximum principle applies (a harmonic function with an interior maximum on a connected open set is constant there, hence everywhere by real analyticity, which is impossible near a pole). Mathlib has no maximum principle or mean value property for harmonic functions in R^d, so this step is not in Lean. This borderline case includes the paper's own setting α = 2 in dimension 4.

**Theorem C (0 < α < d − 2; Lean).** For every d and every 0 < α < d − 2 there is a network (N = 0, positive powers, distinct stations) whose SINR function has a strict local minimum at a point p inside a station-free closed ball. So neither the weak nor the strong principle holds. For α = 2 this means Theorem 3.1 as stated is false for every d ≥ 5; the file also has a separate explicit version for α = 2 with radius 1/1000.

So the weak form of the "if and only if" is fully in Lean (`weak_iff`). The strong form is in Lean on both sides of the threshold (`strong_dichotomy`), and only its borderline case α = d − 2 is by hand.

## Proof idea

Place station i at the origin and invert, y = x/|x|². Since |x − s\_j| = |y − a\_j| / (|y| |a\_j|) with a\_j = s\_j/|s\_j|²,

1/SINR\_i(x) = Σ\_{j≠i} (ψ\_j/ψ\_i) |a\_j|^α |y − a\_j|^(−α) + (N/ψ\_i) |y|^(−α).

So 1/SINR\_i is, in inverted coordinates, a positive combination of the functions |y − a|^(−α), whose Laplacian is α(α + 2 − d) |y − a|^(−α−2).

- If α > d − 2 every term is strictly subharmonic, so 1/SINR\_i has no interior local maximum (the second-derivative test along the coordinate axes). Inversion maps a neighbourhood of a point to a neighbourhood of its image, so 1/SINR\_i has no local maximum at any non-station point in x-space either. The maximum of 1/SINR\_i over the compact closure of D is therefore on the boundary, and strictly above every interior value. That is Theorem A.
- If α = d − 2, add ε|y|² (in x-space, ε|inv(x − s\_i)|²). This is strictly subharmonic, so the same argument puts the maximum of the perturbed function on the boundary; letting ε go to 0 gives the weak principle.
- If α < d − 2 every term is strictly superharmonic. Put 2d poles at c ± e\_k (a cross-polytope around c) with equal weights. By symmetry the Hessian of 1/SINR at c is (Laplacian/d)·I, which is negative definite, so c is a strict local maximum of 1/SINR and its preimage is a strict local minimum of SINR. In Lean, with β = α/2, s = |z|² and v = 2z\_k/(1 + s), each pair of poles contributes (1 + s)^(−β)[(1 − v)^(−β) + (1 + v)^(−β)] ≤ (1 + s)^(−β)(2 + K v²) for small v, with any K > β(β + 1), and (1 + s)^(−β) ≤ 1 − βs + β(β + 1)s². Both one-variable bounds come from a second-derivative test. Together they give a total below 2d for small z ≠ 0 exactly when 2β + 2 < d. For α = 2, d ≥ 5 the file also has an explicit version: with z = y − c and s = |z|² < 1/10, z ≠ 0,
  Σ\_k [1/|z − e\_k|² + 1/|z + e\_k|²] = Σ\_k 2(1 + s)/((1 + s)² − 4 z\_k²) < 2d,
  which uses d(1 − s)² > 4, true for d ≥ 5. Concretely c = 3e\_1, station 0 at the origin with ψ = 1, interferers at a/|a|² with power |a|^(−2) for a = c ± e\_k, N = 0, p = c/9; SINR(p) = 1/(2d) and SINR > 1/(2d) at every other point within distance 1/1000 of p.

Where the paper's argument breaks: its key averaging lemma (Lemma 3.3, the average of ψ/|s − q|² over a sphere of radius r equals ψ/|dist(s,center)² − r²|) is the planar Poisson-kernel identity. In R^d for d ≥ 3 it is false (for distance 2, radius 1: about 0.274 in d = 3 and 0.237 in d = 5, not 1/3; see scripts/numeric\_check\_output.txt). The theorem itself survives for d = 3, 4 with α = 2 by Theorem A and the harmonic case.

## Lean

`lean/SINRMinimumPrinciple.lean` (1,275 lines, Lean 4 + Mathlib, about 22 s, axioms propext, Classical.choice, Quot.sound only). It uses the paper's definitions: `Network` (positions, powers, noise, α; β plays no role in the SINR function), `sinr`, and `WeakMinPrinciple` / `StrongMinPrinciple` over bounded open connected domains whose closure contains no station.

- `SINRT.weak_iff`: for d ≥ 1 and α > 0, the weak principle holds for all networks with exponent α if and only if α ≥ d − 2.
- `SINRT.strong_dichotomy`: the strong principle holds for all networks when α > d − 2, and fails for an explicit network when α < d − 2.
- `SINRT.strong_min_principle`, `SINRT.strong_min_principle_plane` (d = 2, every α > 0), `SINRT.weak_min_principle` (α ≥ d − 2).
- `SINRT.strict_local_min_general`, `SINRT.not_weak_general`, `SINRT.netG_hyps`: the counterexamples for 0 < α < d − 2.
- `SINRT.strict_local_min`, `SINRT.not_weak`, `SINRT.not_strong`: the explicit α = 2, d ≥ 5 counterexample.
- Main tools: `no_local_max` and `no_local_max_eps` (no interior maximum, by a second-derivative test along the axes), `no_max_1d` and `local_max_1d` (one-variable second-derivative tests), `invSinr_eq` (the inversion identity).

Not in Lean: the strong form at α = d − 2.

## Second corollary: the no-free-hole conjecture

### Source

E. Kantor, Z. Lotker, M. Parter, D. Peleg, "The Topology of Wireless Communication", STOC 2011 (arXiv 1103.4566; journal version JACM 62(5), 2015, not read). The network is the same as in the main write-up, with threshold β ≥ 1 and path loss α > 0. A point p is a reception point of station s\_i when SINR(s\_i, p) ≥ β.

- Section 4 conjectures that a reception cell never has a hole free of stations ("type (b2) is an excluded configuration"; the no-free-hole, or NFH, property): for every closed station-free shape C, if all border points of C are reception points of s\_i, then so are all points of C.
- Section 4.2 states the conjecture for the d-dimensional map for every d ≥ 1, and proves it for d = 1 with α = 2.
- The FOCS 2015 minimum-principle paper derives NFH from its Theorem 3.1 (Corollary 3.19), again for α = 2 and every d.

### Result

For α > 0 and d ≥ 1:

- **α ≥ d − 2:** every network (positive powers, N ≥ 0, distinct stations, some interference) has no free holes, for every threshold β. This follows from the weak minimum principle of the main result, applied to the connected component of the interior of C containing the point.
- **0 < α < d − 2:** for every threshold β > 0 (in particular every β ≥ 1) there is a network with a free hole. It has noise 0, positive powers and distinct stations, and its free hole is a closed ball containing no station. Every point on the ball's boundary sphere receives station 0, but its centre does not. The network is the cross-polytope network of the main result, with station 0's power rescaled so that β lies strictly between SINR at the centre and the minimum of SINR on the sphere.

So for the free-space exponent α = 2, the conjecture (and Corollary 3.19 of the FOCS 2015 paper) holds for d ≤ 4 and fails for every d ≥ 5. In the plane it holds for every α > 0.

### Lean

`lean/SINRNoFreeHole.lean` (1,387 lines, about 25 s, axioms propext, Classical.choice, Quot.sound only). It is the main file `SINRMinimumPrinciple.lean`, unchanged, plus a final section with:

- `NoFreeHole A i β`: for every compact C with no station in C, if β ≤ SINR\_i on the frontier of C, then β ≤ SINR\_i on all of C;
- `noFreeHole_of_weak`, `noFreeHole_of_ge` (α ≥ d − 2);
- `not_noFreeHole` (0 < α < d − 2, every β > 0);
- helpers `scaleNet`, `sinr_scale`, `continuousAt_sinr`, `frontier_component_subset`.

### Earlier claims

None found. OpenAlex lists 28 works citing the STOC version and 16 citing the JACM version. By title, none treats higher dimensions; "The topology of wireless communication on a line" (2017) is one-dimensional. GitHub issue, code and README searches ("no-free-hole", "free hole" with SINR, the arXiv id) found only arXiv digest listings and unrelated files. The collections of AI-written results and arXiv have nothing either.

## Scope

**The paper's applications are in the plane with α = 2, and they are not affected.** Theorem A extends them to every α > 0 in the plane. The negative results only concern the paper's claim for general dimension: the free-space case α = 2 holds for d ≤ 4 (strongly for d ≤ 3, and at d = 4 weakly in Lean and strongly by hand) and fails for d ≥ 5.

## Earlier claims

No earlier claim found. Searched: arXiv (title, authors, "SINR minimum principle"), GitHub issues, code and READMEs, several collections of AI-written results, DataCite, the OpenAlex records of both versions (W2199617792, 11 citing works by title; W4226238092, none), and a web search. The 11 citing works are on SINR algorithms and diagrams; none treats other α or other dimensions by title. Not read: the ACM TALG 2023 text (dl.acm.org is unreachable from here and no other full copy was found; its abstract, on the Bar-Ilan and Weizmann research portals, still speaks only of free-space path loss and two-dimensional problems, with higher dimensions as future work), and the full texts of the citing works. If the journal version restricts Theorem 3.1 to the plane, the dimension part only corrects the conference version.

## Files

- `lean/SINRMinimumPrinciple.lean`: the Lean proofs.
- `lean/SINRNoFreeHole.lean`: the same file plus the no-free-hole section.
- `scripts/numeric_check.py`, `scripts/numeric_check_output.txt`: numerical check of the local minimum for several (d, α) and of the sphere averages.
