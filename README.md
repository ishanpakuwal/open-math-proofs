# Open math proofs

Write-ups, Lean files and check scripts for two hundred and sixty-eight results on open questions and conjectures in graph theory, combinatorics, computational and applied mathematics, [physics](#physics) and [computer science](#computer-science).

**AI-assisted proofs (Claude).** Treat each result as a claim to be checked. "Lean-checked" below means that Lean accepted the stated formal theorem. It does not replace a person confirming that the formal statement matches the original question.

The prior-art searches were done from 25 to 30 December 2026. They can miss things, so "none found" does not mean "first". If you know of an earlier proof or find an error, please open an issue.

## Overview

In the "Lean coverage" column, **not complete** means that part of the main answer is proved by hand only or rests on a published theorem that Lean takes as given.

| # | Result | Answer | Lean coverage | Earlier claims |
|---|---|---|---|---|
| 1 | [Wild-matching Ramsey numbers of cycles](#1-wild-matching-ramsey-numbers-of-cycles) | Two families of values determined | Full result | **Claimed earlier by others** |
| 2 | [Subcubic spanning trees](#2-subcubic-spanning-trees-under-an-ore-type-condition) | Yes | **Not complete:** some steps only | **Claimed earlier by others** |
| 3 | [Algebraic connectivity bound](#3-algebraic-connectivity-and-far-apart-vertices) | Conjecture proved | Full result | **Claimed earlier by others** |
| 4 | [Cops and Attacking Robbers ratios](#4-cops-and-attacking-robbers-ratios) | Yes, in a stronger form | Full result | **Original question already claimed by others** |
| 5 | [Distance eigenvalue −1 of trees](#5-the-distance-eigenvalue-1-of-a-family-of-trees) | Yes | Full result | None found |
| 6 | [Nath–Paul conjecture](#6-the-nathpaul-conjecture) | Conjecture proved | Full result | None found |
| 7 | [Bapat's monotonicity conjectures](#7-bapats-monotonicity-conjectures) | Both disproved | Full counterexamples | **Claimed earlier by others** |
| 8 | [Adding an arc to a digraph](#8-adding-an-arc-to-a-digraph) | No (a small counterexample) | Full counterexample | None found |
| 9 | [Trees with few distinct level eigenvalues](#9-trees-with-few-distinct-level-eigenvalues) | Partial: 3 and 4 eigenvalues settled | Full result (3 and 4 eigenvalues) | **One part already known** |
| 10 | [Two binary tree patterns](#10-two-binary-tree-patterns) | Yes, the counts are equal | Full result | **Claimed earlier by others** |
| 11 | [Permutations with few inversions](#11-permutations-with-few-inversions) | Conjecture proved | Full conjecture; an explicit formula by hand | **Claimed earlier by others** |
| 12 | [Bijections of p-element subsets](#12-bijections-of-p-element-subsets) | Partial: a middle range stays open | Everything claimed | None found |
| 13 | [Sandpile group of a cycle of cliques](#13-sandpile-group-of-a-cycle-of-cliques) | Conjecture proved | Full result | **Claimed earlier by others** |
| 14 | [Distance-critical graphs](#14-distance-critical-graphs) | Partial: a smaller example, exact minimum open | Example checked | None found |
| 15 | [Scheduling with k rejections](#15-scheduling-with-k-rejections) | One half of a conjecture proved | **Not complete:** reduction and algorithm; the step to "NP-hard" by hand | None found |
| 16 | [Worst-case divergence from exponential families](#16-worst-case-divergence-from-exponential-families) | Numerical part of a conjecture proved | Full numerical part | **Claimed earlier by others** |
| 17 | [A beta-function inequality](#17-a-beta-function-inequality) | Conjecture proved | Full inequality; not the authors' reduction to it | **Claimed earlier by others** |
| 18 | [Representation number of king graphs](#18-representation-number-of-king-graphs) | Partial: boards whose shorter side is 3 to 16 | Everything claimed | None found |
| 19 | [Representation number of toroidal grids](#19-representation-number-of-toroidal-grids) | Conjecture disproved | Disproof and both families; three small grids by SAT solver | None found |
| 20 | [Counting king permutations](#20-counting-king-permutations) | Two counting questions answered | Full result | **Claimed earlier by others** |
| 21 | [Billiard orbits in fat hooks](#21-billiard-orbits-in-fat-hooks) | Partial: a fast method, closed formulas in four cases | Everything claimed | **Partly claimed earlier** |
| 22 | [Representation number of bishop graphs](#22-representation-number-of-bishop-graphs) | Partial: boards with four rows | Everything claimed | **Claimed earlier by others** |
| 23 | [Fourier spectral method for advection](#23-fourier-spectral-method-for-advection) | Conjecture proved | Full result | None found |
| 24 | [Positivity of three-stage Runge–Kutta methods](#24-positivity-of-three-stage-rungekutta-methods) | Conjecture proved | Full result | None found |
| 25 | [Limit of a permutation-mixture permanent](#25-limit-of-a-permutation-mixture-permanent) | Conjecture proved | Full result | None found |
| 26 | [Triangular ratio metric balls](#26-triangular-ratio-metric-balls) | Conjecture proved | Full result | **Claimed earlier by others** |
| 27 | [Consecutive patterns in cyclic permutations](#27-consecutive-patterns-in-cyclic-permutations) | One conjecture proved, one question answered | Full result | **Partly claimed earlier** |
| 28 | [Non-extendable crucial permutations](#28-non-extendable-crucial-permutations) | No others exist | Full result | None found |
| 29 | [Equal splits in cross-fit likelihood ratio tests](#29-equal-splits-in-cross-fit-likelihood-ratio-tests) | Partial: conjecture false for small error levels | Main statement; a sharper condition in dimension 1 by hand | **Claimed earlier by others** |
| 30 | [Symmetries of the Gauss–Kuzmin measure](#30-symmetries-of-the-gausskuzmin-measure) | Partial: three of four conjectures proved | Everything claimed | **Claimed earlier by others** |
| 31 | [Replacer invaders on regular graphs](#31-replacer-invaders-on-regular-graphs) | Partial: false for small fitness | Counterexample checked in full | None found |
| 32 | [Irreducible bicrucial permutations](#32-irreducible-bicrucial-permutations) | Partial: another length exists | Example checked | None found |
| 33 | [Type B noncrossing partitions](#33-type-b-noncrossing-partitions) | Two conjectures proved | **Not complete:** counting formulas only, assuming one cited theorem | **Claimed earlier by others** |
| 34 | [Partition models are not always optimal](#34-partition-models-are-not-always-optimal) | Conjecture false | Counterexample for tiny prior parameters; the uniform prior by script | None found |
| 35 | [Flag descents in wreath product quotients](#35-flag-descents-in-wreath-product-quotients) | Conjecture proved | Full conjecture; two side remarks by hand | None found |
| 36 | [Inverse descents and Lipschitz polytopes](#36-inverse-descents-and-lipschitz-polytopes) | Conjecture proved | Full result | None found (published version partly read) |
| 37 | [Short chords in chord diagrams](#37-short-chords-in-chord-diagrams) | Conjecture proved | Full result | None found |
| 38 | [A graph family from order polynomials](#38-a-graph-family-from-order-polynomials) | Problem answered, conjecture proved | Full result | None found |
| 39 | [Singer cycles from tridiagonal matrices](#39-singer-cycles-from-tridiagonal-matrices) | Partial: one conjecture and half of another | Everything claimed | **Claimed earlier by others** |
| 40 | [Finite-difference schemes for advection](#40-finite-difference-schemes-for-advection) | False as worded; open for the standard schemes | Counterexamples checked | None found |
| 41 | [Wilf equivalence and cross equivalence](#41-wilf-equivalence-and-cross-equivalence) | Partial: one direction false, the other open | Counterexample checked | **Claimed earlier by others** |
| 42 | [Smallest 3-designs of perfect matchings](#42-smallest-3-designs-of-perfect-matchings) | Smallest order found | Smallest order checked | Question already answered by others |
| 43 | [Sums behind Riemann's non-differentiable function](#43-sums-behind-riemanns-non-differentiable-function) | Conjecture false; true order found | Full result | None found |
| 44 | [Clearing the diagonals of two matrices](#44-clearing-the-diagonals-of-two-matrices) | Conjecture false for every n ≥ 3 | Full result | **Same example proposed earlier, without a complete proof**; a 2025 preprint claims the opposite |
| 45 | [Commutators and discrepancy values](#45-commutators-and-discrepancy-values) | Conjecture false | Full result | None found for the conjecture |
| 46 | [Spherical caps and HEALPix pixels](#46-spherical-caps-and-healpix-pixels) | Conjecture false at every resolution | Full result; larger counts by script | None found (journal version not read) |
| 47 | [Determinants of Catalan-type residues](#47-determinants-of-catalan-type-residues) | Two conjectures proved, a third corrected | Full result | **Partly claimed earlier** |
| 48 | [Smallest eigenvalues of B-spline stiffness matrices](#48-smallest-eigenvalues-of-b-spline-stiffness-matrices) | Conjecture proved | Full conjecture; the convergence rate by hand | None found (some books not read) |
| 49 | [Two Hankel determinants of Krattenthaler](#49-two-hankel-determinants-of-krattenthaler) | Both formulas false as printed; corrected | Full result | None found (journal version not read) |
| 50 | [Sylvester matrices with Sylvester inverses](#50-sylvester-matrices-with-sylvester-inverses) | They exist exactly when q ≥ 3 | Full result | None found |
| 51 | [Permutations with order coprime to m](#51-permutations-with-order-coprime-to-m) | Yes, for every square-free m | Full result | None found |
| 52 | [A field problem behind permutation codes](#52-a-field-problem-behind-permutation-codes) | Conjecture proved; computer claim corrected | Conjecture and correction; large odd sizes by hand | None found (journal version not read) |
| 61 | [The path has the fewest alternating labelings](#61-the-path-has-the-fewest-alternating-labelings) | Conjecture proved | Full result | None found (journal version not read) |
| 62 | [When greedy change-making stays optimal](#62-when-greedy-change-making-stays-optimal) | Conjecture false | Full result | None found (journal version not read) |
| 63 | [Involutions avoiding 3412 and a layered pattern](#63-involutions-avoiding-3412-and-a-layered-pattern) | Conjecture proved | Full conjecture; the explicit formula by hand | **Claimed earlier by others** |
| 64 | [Two patterns in Schröder-type permutations](#64-two-patterns-in-schröder-type-permutations) | Conjecture proved | All cases m, k ≥ 3; the easy cases k ≤ 2 by hand | None found |
| 65 | [Signs in a tree invariant](#65-signs-in-a-tree-invariant) | Both conjectures proved | Full result | None found (journal version not read) |
| 66 | [Factoring the region count of a graph](#66-factoring-the-region-count-of-a-graph) | Conjecture false | Both 6-vertex counterexamples; the searches by script | None found (journal version not read) |
| 71 | [Up steps in lattice paths](#71-up-steps-in-lattice-paths) | Conjecture proved, with a more general formula | Full result | None found |
| 75 | [A variant of Wythoff's game](#75-a-variant-of-wythoffs-game) | Conjecture disproved, with the smallest counterexample | Full counterexample | None found |
| 76 | [Interval colourings of K(1,m,n)](#76-interval-colourings-of-k1mn) | Conjecture proved | Full conjecture | None found |
| 77 | [Nested colourings of a graph and its complement](#77-nested-colourings-of-a-graph-and-its-complement) | Conjecture proved | Full conjecture | None found |
| 78 | [Counting subdivisions of K4](#78-counting-subdivisions-of-k4) | Conjecture disproved, with the smallest counterexample | Full counterexample; the exact minimum values by computer | None found |
| 79 | [Sums of k and k + 1 distinct integers](#79-sums-of-k-and-k--1-distinct-integers) | No (a small counterexample) | Full counterexample | None found |
| 99 | [Average size of simultaneous core bipartitions](#99-average-size-of-simultaneous-core-bipartitions) | Two conjectures proved | Both conjectures | None found |
| 100 | [Average size for two coprime core conditions](#100-average-size-for-two-coprime-core-conditions) | Conjecture proved | Full conjecture | None found |
| 101 | [A divisibility conjecture for core partitions](#101-a-divisibility-conjecture-for-core-partitions) | Conjecture proved | Full conjecture, and the count it rests on | None found |
| 102 | [Independent sets in token graphs](#102-independent-sets-in-token-graphs) | Conjecture proved | Full conjecture | None found |
| 103 | [The middle matrix in CUR decompositions](#103-the-middle-matrix-in-cur-decompositions) | Yes, always | Full answer | None found |
| 104 | [Uniqueness of cyclic descent maps](#104-uniqueness-of-cyclic-descent-maps) | No (a small counterexample) | Full counterexample | None found |
| 105 | [Roots of the polynomials F_r of Alabdulmohsin](#105-roots-of-the-polynomials-f_r-of-alabdulmohsin) | Conjecture disproved | Full counterexample; the counts for other r by computer | None found |
| 106 | [Products of associated Hermite polynomials](#106-products-of-associated-hermite-polynomials) | Conjecture disproved | Full counterexample | None found |
| 107 | [Diagram matroids and positroids](#107-diagram-matroids-and-positroids) | Two conjectures proved | Both conjectures | None found |
| 108 | [Counting permutations sortable by block swaps](#108-counting-permutations-sortable-by-block-swaps) | Conjecture proved, and a formula for the other half of the cases | Full result | None found |
| 109 | [An operator inequality conjecture of Conde, Moslehian and Seddik](#109-an-operator-inequality-conjecture-of-conde-moslehian-and-seddik) | Conjecture settled: true for k = 0, false for every other k up to 2 | Full result; a consequence for a theorem of the paper is by hand | None found |
| 128 | [The smallest saturated matrices for a three-row pattern](#128-the-smallest-saturated-matrices-for-a-three-row-pattern) | Conjecture proved | Full conjecture | None found (one citing survey read only in part) |
| 129 | [Saturated matrices without a triangle pattern](#129-saturated-matrices-without-a-triangle-pattern) | Conjecture proved (same paper as 128) | Full conjecture | None found (one citing survey read only in part) |
| 135 | [A strictly convex set with a non-open projection](#135-a-strictly-convex-set-with-a-non-open-projection) | No, from dimension 2 on (a counterexample) | Full counterexample; also the positive answer in dimension 1 | None found (two related papers could not be opened) |
| 136 | [Line intersections that reach every rational point](#136-line-intersections-that-reach-every-rational-point) | Conjecture proved | Full conjecture | None found |
| 137 | [Words in two positive definite 2×2 matrices](#137-words-in-two-positive-definite-22-matrices) | Question answered: no | Full answer | None found |
| 138 | [Deep holes that see their lattice differently](#138-deep-holes-that-see-their-lattice-differently) | No (a small counterexample) | Full counterexample | None found |
| 139 | [Two conjectures on entrywise products of matrices](#139-two-conjectures-on-entrywise-products-of-matrices) | Two conjectures disproved (3×3 counterexamples) | Full counterexamples; also the replacement theorems | None found |
| 142 | [Which powers of polynomials can be dependent](#142-which-powers-of-polynomials-can-be-dependent) | Conjecture proved, with two variables | Full conjecture, in the stronger form | None found |
| 143 | [Large symbols for small Toeplitz matrices](#143-large-symbols-for-small-toeplitz-matrices) | Conjectured inequality proved for every size | Full answer to Question 1; Question 2 stays open | None found |
| 144 | [Local minima of the commutator norm](#144-local-minima-of-the-commutator-norm) | Conjecture disproved | Full counterexample (size 4); the families for all n are by hand | None found |
| 145 | [Spaces of matrices over the field with two elements](#145-spaces-of-matrices-over-the-field-with-two-elements) | Open question answered: no | Full counterexample over F₂ for every n; larger small fields stay open | None found |
| 146 | [Locally linearly dependent spaces over the field with two elements](#146-locally-linearly-dependent-spaces-over-the-field-with-two-elements) | Open question answered: no | Full counterexample over F₂ for every n; larger small fields stay open | n = 2 follows from the author's own classification |
| 147 | [Coefficients of Eisenstein polynomials in the Carlitz tower](#147-coefficients-of-eisenstein-polynomials-in-the-carlitz-tower) | Conjecture settled: true for prime q, false otherwise; corrected form proved | Full result, including the paper's valuation and fixed field, with nothing assumed | None found |
| 148 | [Twin and reciprocal tetrahedra](#148-twin-and-reciprocal-tetrahedra) | Conjecture disproved | Full result for labelled tetrahedra, with nothing assumed | None found |
| 149 | [Simplices with nonobtuse faces of a given size](#149-simplices-with-nonobtuse-faces-of-a-given-size) | Conjecture proved (one bound read as a misprint) | Full conjecture | None found (journal version and a 2020 book not read) |
| 150 | [Pairs on which a rearrangement adds like XOR](#150-pairs-on-which-a-rearrangement-adds-like-xor) | Conjecture disproved for every n ≥ 5 | Full result | None found |
| 151 | [Degenerate tetrahedra two to two](#151-degenerate-tetrahedra-two-to-two) | Conjecture 6 proved | Full conjecture | None found (journal version not read) |
| 152 | [Idempotents that generate the algebra of a Leonard system](#152-idempotents-that-generate-the-algebra-of-a-leonard-system) | Conjecture 28.9 proved | Full conjecture | None found (journal version not read) |
| 153 | [Tied rogue-taxon placements and the Robinson–Foulds distance](#153-tied-rogue-taxon-placements-and-the-robinsonfoulds-distance) | Question answered (yes) | Full answer | None found; a short corollary of a known lemma |
| 154 | [The safety radius of NEME tends to 0](#154-the-safety-radius-of-neme-tends-to-0) | Conjecture proved | Full answer | None found; rooted analogue of a known result for OLS minimum evolution |
| 155 | [Congruent Sturmian factor simplices](#155-congruent-sturmian-factor-simplices) | Conjecture proved | Full answer | None found |
| 156 | [UPGMA is within a factor n/2 of the minimum NEME score](#156-upgma-is-within-a-factor-n2-of-the-minimum-neme-score) | Conjecture proved | Full answer | None found |
| 157 | [2n − 4 persistent characters determine a rooted binary tree](#157-2n--4-persistent-characters-determine-a-rooted-binary-tree) | Conjecture proved | Full answer | None found |
| 158 | [The third term of the p-adic splitting probability](#158-the-third-term-of-the-p-adic-splitting-probability) | Conjecture proved; question answered (yes) | Full answer | None found |
| 159 | [Integrality of the negative type gap for weighted Hamming cubes](#159-integrality-of-the-negative-type-gap-for-weighted-hamming-cubes) | Observation proved | Full answer | None found; the gap formula is a special case of Wolf's |
| 160 | [Correction to a roundness example for four points on the circle](#160-correction-to-a-roundness-example-for-four-points-on-the-circle) | Example and remark corrected | Full answer | None found |
| 166 | [Both gaps around Sparr's classes of matrix monotone functions are nonempty](#166-both-gaps-around-sparrs-classes-of-matrix-monotone-functions-are-nonempty) | Open problem settled: M\_n ⊄ P\_(n+1) for n ≥ 1 and P\_n ⊄ M\_n for n ≥ 2, on (0, ∞) and on bounded intervals | Full result | None found; closest is Osaka–Tomiyama 2008, Prop. 2.3 |
| 167 | [All inclusions between the interpolation classes and the matrix monotone classes are proper](#167-all-inclusions-between-the-interpolation-classes-and-the-matrix-monotone-classes-are-proper) | Conjecture 3.4 proved: every inclusion in P⁰\_(n+1) ⊆ C\_(2n+1) ⊆ C\_(2n) ⊆ P⁰\_n is proper | Full result | One of the three inclusions was stated first by Osaka–Tomiyama 2008 |
| 168 | [Subdivided graphs with a theta never have negative type](#168-subdivided-graphs-with-a-theta-never-have-negative-type) | Conjecture 9 proved: the 3-subdivision of a graph with a K\_(2,3) minor never has negative type | Full result for Conjecture 9; the extension to odd k ≥ 5 by hand | None found |
| 171 | [A zero entry in the critical vector at the supremal p-negative type](#171-a-zero-entry-in-the-critical-vector-at-the-supremal-p-negative-type) | Conjecture 6.3.2 disproved: a 7-point graph metric whose critical vector has a zero entry | Full counterexample | None found |
| 172 | [Malamud's necessary conditions for compressions of normal matrices are not sufficient](#172-malamuds-necessary-conditions-for-compressions-of-normal-matrices-are-not-sufficient) | Final remark 2 answered (no): a 4×4 counterexample with a 2-dimensional compression | Full counterexample | None found |
| 179 | [Genus g partition posets are not rank-symmetric](#179-genus-g-partition-posets-are-not-rank-symmetric) | Yip's Conjecture 4.16 proved: for g ≥ 2 and n > 2g + 2 the bottom rank is strictly larger than the top rank | Full result | None found |
| 181 | [Equational laws are not stable in general](#181-equational-laws-are-not-stable-in-general) | Question from the Equational Theories Project answered: no, for Equations 12, 387 and 2076, and for the 6-operation law (x◇y)◇(z◇w) = (x◇(z◇w))◇y even when everything true in its finite models holds almost everywhere | Full proof (the count of 346 short laws is a computation) | Kocsis (Zulip, 2024) for a system of laws; ChenKaichen-SCUT/logics (20 Dec 2026) for every law with each variable once per side (including Theorem 2's law) and Equation 12, with finite targets |
| 182 | [Acyclic orientations: the join conjecture is false](#182-acyclic-orientations-the-join-conjecture-is-false) | Conjecture 3.11 of Cameron, Glass, Rekvényi and Schumacher disproved: a(G₁) = a(G₂) = 24 but a(G₁ + K₁) = 240 > 216 = a(G₂ + K₁) | Full for the 5-vertex example; the strict version fails by a multipartite example that is computed, not in Lean | None found |
| 183 | [A non-composite polynomial with neither additive nor multiplicative structure that is not an almost strong expander](#183-a-non-composite-polynomial-with-neither-additive-nor-multiplicative-structure-that-is-not-an-almost-strong-expander) | Two footnote questions in Tao's *Expanding polynomials over finite fields*: P = uv(u + v + 1)² obeys (pgh) without (pmult) or (padd), is non-composite, and is a moderate but not an almost strong expander | First footnote: full Lean; second footnote: by hand, via Tao's moderate expansion theorem | None found |
| 184 | [Domination in Knödel graphs: Conjecture 4.1 is false](#184-domination-in-knödel-graphs-conjecture-41-is-false) | Conjecture 4.1 of Racicot and Rosso fails at n = 24: γ(KG₂₄) = 6, while the conjecture gives at most 5. Points out a clash with the paper's own Corollary 3.6 | Full for n = 24; the infinite family and n = 22 are not in Lean | Implied by the paper's Corollary 3.6; γ(KG₂₄) = 6 is in DeepMind's formalization, which still lists the conjecture as open |
| 185 | [Edge dimension and fractional edge dimension: Question 3.11 of Yi, second part, is false](#185-edge-dimension-and-fractional-edge-dimension-question-311-of-yi-second-part-is-false) | A 9-vertex graph with dim = 3 < edim = 4 but dim\_f = 3 > edim\_f = 5/2; the first part of the question stays open | Full for the counterexample | None found |
| 186 | [Ehrhart polynomial roots are not bounded by the successive minima in mean square](#186-ehrhart-polynomial-roots-are-not-bounded-by-the-successive-minima-in-mean-square) | Problem 5.1 of Henk, Schürmann and Wills answered no for every n ≥ 3: conv{±e₁, ±e₂, ±(1,1,9)} has Σγᵢ² = 9/16 > 19/36 = Σ(λᵢ/2)² | Full for the 3-dimensional counterexample; the family and n ≥ 4 by hand | None found |
| 187 | [Elkies' Conjecture B on lattice densities holds exactly when n < √k](#187-elkies-conjecture-b-on-lattice-densities-holds-exactly-when-n--k) | Elkies' Conjecture B (1999), that a set in ℤᵏ whose points have at most n < k neighbours in it has density at most 1/2, holds exactly when n² < k. Δ₃(2) ≥ 109/216; also Δₖ(n) ≥ 2(n+1)/(3(k+1)), so Δₖ(k−1) → 2/3. Further result: 7/10 ≤ Δ₄(5) < 8/11, as Elkies expected | Full result | Both halves rest on known theorems: Huang (2019) and Potechin–Tsang for the bound, Chung–Füredi–Graham–Seymour and García-Marco–Knauer for the constructions. The link to Elkies' question was not found |
| 193 | [Kashiwabara's conjecture fails for every complete bipartite league K\_{k,k} with k ≥ 5](#193-kashiwabaras-conjecture-fails-for-every-complete-bipartite-league-k_kk-with-k--5) | Kashiwabara's Conjecture 21 (Electron. J. Combin. 2009), that every complete bipartite league K\_{k,k} is B-factorizable, is false: K\_{k,k} is B-factorizable exactly when k ≤ 4 | Full result | None found for bipartite leagues; Briskorn's conjecture for complete leagues was refuted by Garcia-Milà (Zenodo, Dec 2026) |
| 194 | [Jimbo's conjecture on Eulerian recurrent lengths fails for K\_15](#194-jimbos-conjecture-on-eulerian-recurrent-lengths-fails-for-k_15) | Jimbo's conjecture e(Kₙ) = n − 4 for odd n ≥ 15 is false at n = 15: an explicit Eulerian circuit of K\_15 has shortest subcycle 12, so e(K\_15) ≥ 12. With the known upper bound n − 3 this gives e(K\_15) = 12; that equality rests on the cited bound | Full for e(K\_15) ≥ 12; the upper bound is cited, not in Lean | None found |
| 195 | [Burstein pattern-count inequalities: the variance-ratio conjecture and strictness for words](#195-burstein-pattern-count-inequalities-the-variance-ratio-conjecture-and-strictness-for-words) | Burstein (2002) conjectured that the smallest leading variance coefficient of pattern counts in random permutations, divided by the largest, tends to 0 as the pattern length grows, and that his word inequality is strict whenever the pattern uses at least two letters. Both are true. His Conjecture 1 (strictness for permutations) was already proved by Burstein and Hästö (2004) | Full result | Conjecture 1: Burstein–Hästö (2004, Lemma 4.3), later Bóna (2007, Proposition 1) and Janson–Nakamura–Zeilberger (2015). None found for the other two |
| 196 | [The d-rigidity matroid of a represented matroid is not a combinatorial invariant](#196-the-d-rigidity-matroid-of-a-represented-matroid-is-not-a-combinatorial-invariant) | Develin, Martin and Reiner (2005) asked whether the d-rigidity matroid of a represented matroid depends only on the matroid. No, for every d ≥ 3: two representations of U\_{3,6} over ℚ, six points on a conic and six points not on a conic, give different d-rigidity matroids | Full result | None found; small (the matroid for d ≥ r is the symmetric square of the representation, and symmetric squares are known not to be matroid invariants) |
| 197 | [A 3-generator lattice of relatively convex sets with infinite chains both ways and an infinite antichain](#197-a-3-generator-lattice-of-relatively-convex-sets-with-infinite-chains-both-ways-and-an-infinite-antichain) | Bergman (2005) knew no 3-generator lattice of convex sets, relative or absolute, with both infinite ascending and descending chains, or with an infinite antichain. For relatively convex sets there is one: a set S ⊂ ℝ⁴ made of ten segments through the origin and three relatively convex subsets generate a sublattice of RelConv(S) with all three. Ordinary convex sets (Conv(ℝⁿ)) and the planar case stay open | Full result | None found |
| 198 | [Lengths of matrix algebras generated by Lie algebra representations](#198-lengths-of-matrix-algebras-generated-by-lie-algebra-representations) | Constantine and Darnall (2005) left open whether the bound 2n − 3 on the length of the matrix algebra generated by an n-dimensional Lie algebra representation is sharp. In characteristic 0 (or characteristic > n) it is not for n ≥ 3: the sharp bound is n − 1. In characteristic p the stated bound 2n − 3 is false: a 2-dimensional Lie algebra of p × p matrices has length 2p − 2. Characteristic p ≤ n other than n = p stays open | Full result | None found; the characteristic-0 argument may be folklore |
| 199 | [Invertibility is not enough for generalized symmetric word equations](#199-invertibility-is-not-enough-for-generalized-symmetric-word-equations) | Hillar and Johnson (2004) proved that A^{p₁}C₁A^{p₂}⋯C₁\*A^{p₁} = P has a positive definite solution for every positive definite P when the C\_i are completely invertible, and had no example showing that invertibility alone is not enough. Here is one: A σ A² σ\* A = diag(1, 4), with σ the 2 × 2 swap, has no positive definite solution. By hand, invertibility does suffice for one C when p₂ < 2p₁ | Full result | None found; the example is elementary and may be known |
| 200 | [A rank-one projection that restricts to the trace on a real spin factor](#200-a-rank-one-projection-that-restricts-to-the-trace-on-a-real-spin-factor) | Størmer (2016) asked whether, for some n, a one-dimensional projection p in the real-type algebra A\_{2n} makes Tr(p·) the trace on the spin factor V\_{2n}. Yes: at n = 4 (in Lean), and by hand exactly for n ≡ 0, 1 (mod 4), n ≥ 4. The key fact is a 1981 theorem of Ferus, Karcher and Münzner on Clifford systems | Full result (n = 4; the classification for all n is by hand) | The key theorem is Ferus–Karcher–Münzner 1981; no earlier answer to Størmer's question found |
| 201 | [Seven equidistant points in five-dimensional ℓ\_p space](#201-seven-equidistant-points-in-five-dimensional-ℓ_p-space) | Swanepoel (2004) found more than d + 1 equidistant points in ℓ\_p^d, for some 1 < p < 2, in dimension 4 and in every dimension from 6 on, leaving 3 and 5 open. For d = 5: seven such points exist in ℓ\_p^5 for an explicit p ≈ 1.4284, and (by hand) for every p in (1, 1.4284 − 10⁻⁸]; d = 3 stays open. | Full result (for one exponent p in (1, 2); the range of p is by hand) | None found |
| 202 | [Isomorphic coloring complexes force isomorphic graphs on five or more vertices](#202-isomorphic-coloring-complexes-force-isomorphic-graphs-on-five-or-more-vertices) | Yes for d ≥ 5; for d = 4 the paper's two-edge pair is the only exception | Full result (d ≥ 5 and the d = 4 example in Lean; that the d = 4 example is the only one is checked by script) | None found; Jonsson 2005 read only as an abstract |
| 203 | [Which facets of the quasi-semimetric cone are adjacent, for every number of points](#203-which-facets-of-the-quasi-semimetric-cone-are-adjacent-for-every-number-of-points) | All four parts of Deza–Dutour–Panteleeva's Conjecture 1 hold for every n ≥ 3 (adjacency rule, induced subgraph, diameter 2); that the OT and NN inequalities are facets of OMCUT\_n was already known (Fiorini–Fishburn 2004) | Full result | Adjacency rule posed by Deza–Panteleeva 2000, proved there for n ≤ 4, still a conjecture in the 2019 survey; facets of OMCUT\_n due to Fiorini–Fishburn; 2016 book by Deza, Deza and Dutour Sikirić not read |
| 204 | [A cubic graph with no Petersen minor that is not B-factorizable](#204-a-cubic-graph-with-no-petersen-minor-that-is-not-b-factorizable) | Yes: an explicit planar cubic graph on 10 vertices | Full result (planarity, which the proof does not need, is not in Lean) | None found; Garcia-Milà (Zenodo, Dec 2026) treats the complete 26-team league, abstract read, PDF not read |
| 205 | [Multi-annular non-crossing permutations are not generated by disc ones under rotations](#205-multi-annular-non-crossing-permutations-are-not-generated-by-disc-ones-under-rotations) | No: for every l ≥ 3 and all circle sizes, a 3-cycle through the first points of three circles is multi-annular non-crossing (equality in (8.1)) but is not a rotation-conjugate of a disc non-crossing permutation | Full result (every l ≥ 3, all sizes, the paper's visiting order); the remark on every visiting order is checked by computer for small sizes only | None found; the authors left this inclusion open (Remark 8.6) |
| 206 | [Two even symmetric dodecics of Goel, Kuhlmann and Reznick: Q₃ is a sum of squares, Q₄ is not](#206-two-even-symmetric-dodecics-of-goel-kuhlmann-and-reznick-q-is-a-sum-of-squares-q-is-not) | Q₃ is a sum of squares (ten explicit squares); Q₄ is not (explicit separating functional) | Full result (both halves; Q₄ being psd is the paper's Theorem 4.4) | None found; the remark is quoted from the arXiv version, the journal's Section 4 was not readable |
| 208 | [A semidistributive, trim lattice with no SB-labelling](#208-a-semidistributive-trim-lattice-with-no-sb-labelling) | No: an 11-element lattice is meet- and join-semidistributive and trim but has no SB-labelling, answering McConville and both of Mühle's questions | Full result | Credited: McConville's own Figure 3 is the same lattice without the new top element (not semidistributive there) |
| 209 | [Every metric space with at most 13 points has a nearest-neighbour representation in 3-space](#209-every-metric-space-with-at-most-13-points-has-a-nearest-neighbour-representation-in-3-space) | Yes: Heitzig's Conjecture 7 holds, and 13 is sharp; his Conjecture 12 (order accuracy at least 1/2 on the line) also holds | Full result (both conjectures in Lean; the sharpness of 13 by hand, from Musin–Tarasov) | None found |
| 210 | [The signature-4 triangulation of the 6-cube: the Joswig–Witte system has no real solution for small s](#210-the-signature-4-triangulation-of-the-6-cube-the-joswigwitte-system-has-no-real-solution-for-small-s) | Yes: the seven polynomials F\_{C6,j,s} have no common real zero for 0 < s ≤ 12⁻³⁵, so by the authors' reduction the triangulation is nice | Full result (the problem as posed, in Lean; niceness and the d ≡ 2 mod 4 bound follow from the authors' theorems, not in Lean) | None found; Witte's 2007 thesis chapter on cubes unread |
| 211 | [Finite additive posets need not be plain or have a rank (Turaev's questions)](#211-finite-additive-posets-need-not-be-plain-or-have-a-rank-turaevs-questions) | No: a 16-element additive poset is not plain and has no rank, and another has a rank but is not plain; every rank of a finite additive poset comes from an injective morphism into a powerset | Full result (both examples in Lean; the statement on ranks by hand) | None found |
| 212 | [The octahedron answers Mandelshtam's questions on pattern-avoiding representations of circle graphs](#212-the-octahedron-answers-mandelshtams-questions-on-pattern-avoiding-representations-of-circle-graphs) | No to both of Mandelshtam's questions: the octahedron K₂,₂,₂ is a circle graph on 6 vertices that is neither 132- nor 123-representable (smaller than 2K₄ and the 7-vertex star); computed: exactly four 6-vertex graphs are not 132-representable and four are not 123-representable | Full result for Mandelshtam's questions (the octahedron in Lean); the lists of four and the 5-vertex case are computed, not in Lean | Gao–Kitaev–Zhang's own question on six vertices was already answered by their remark on prisms |
| 213 | [Four questions of Brenti, Reiner and Roichman on alternating subgroups of Coxeter groups have negative answers](#213-four-questions-of-brenti-reiner-and-roichman-on-alternating-subgroups-of-coxeter-groups-have-negative-answers) | No to Questions 2.5.7, 2.6.2, 2.6.3 and 2.6.4: one system of type B₃ fails all four, and A₃ fails the last three | Full result | None found |
| 214 | [Twisted identities in a Coxeter group whose graph is a tree need not form a graded poset](#214-twisted-identities-in-a-coxeter-group-whose-graph-is-a-tree-need-not-form-a-graded-poset) | No to Hultman's Question 6.2: for the affine group C̃₃ with the diagram flip, an interval has maximal chains of 5 and 6 steps | Full result | None found |
| 215 | [The quotient matrix misses the second eigenvalue of the full-flag Johnson graph FJ(n, n−1)](#215-the-quotient-matrix-misses-the-second-eigenvalue-of-the-full-flag-johnson-graph-fjn-n1) | No to Huang, Huang and Cioabă's Problem 5.3 at r = n − 1: for n = 4 the second eigenvalue is at least 1 + √2, while the quotient matrix gives at most −3 + √10; n = 5 to 10 computed | Full result | None found |
| 216 | [The unique steady state of a phosphorylation cascade can be unstable, and the cascade can oscillate (Feliu–Wiuf's Motif (j))](#216-the-unique-steady-state-of-a-phosphorylation-cascade-can-be-unstable-and-the-cascade-can-oscillate-feliuwiufs-motif-j) | No, stability fails: explicit rate constants, all inside the range 10⁻⁶ to 10⁴ sampled in earlier work, give a unique positive steady state that is linearly unstable and not Lyapunov stable; the same holds for cascades of any length n ≥ 2, and a Hopf bifurcation gives periodic orbits (by hand, with an exact certificate) | Full result for two layers (the instability, linear and nonlinear, in Lean); the oscillation and the longer cascades by hand | None found |
| 218 | [Same refined spectra do not make complements cospectral](#218-same-refined-spectra-do-not-make-complements-cospectral) | No to Hayat, Javaid and Koolen's Question 3.4, as the authors expected: two connected graphs on 6 vertices have the same refined spectrum, but their complements are not cospectral | Full result | None found |
| 219 | [The hypercube Q₆ is ℤ₂⁶-distance antimagic, completing the classification of hypercubes](#219-the-hypercube-q-is-ℤ-distance-antimagic-completing-the-classification-of-hypercubes) | Yes to Cichacz, Froncek, Sugeng and Zhou's Problem 3: an explicit labelling of Q₆; with their results, Q\_d is ℤ₂^d-distance antimagic exactly when d ≠ 2 | Full result | None found |
| 220 | [A 5 × 5 counterexample to the sepr-sequence conjecture for sign patterns, the smallest order](#220-a-5--5-counterexample-to-the-sepr-sequence-conjecture-for-sign-patterns-the-smallest-order) | Conjecture 3.8 of Hogben, Lin, Olesky and van den Driessche was already refuted by Shitov with a 12 × 12 pattern; here a 5 × 5 counterexample, the smallest possible order | Full result | Refuted earlier by Shitov (12 × 12, 2019); only the order 5 is new |
| 221 | [Matching and lattice-path determinants of lozenge regions (Cook and Nagel, Question 12.1)](#221-matching-and-lattice-path-determinants-of-lozenge-regions-cook-and-nagel-question-121) | No as stated: a 10-triangle region has \|det Z(T)\| = 1 but \|det N(T)\| = 2, which also breaks the paper's Theorem 5.9 outside triangular regions; yes for every balanced region once lattice paths are counted inside the region | Full result | None found |
| 222 | [Subdividing one edge can lower, and contracting one edge can raise, the packing chromatic number by any amount](#222-subdividing-one-edge-can-lower-and-contracting-one-edge-can-raise-the-packing-chromatic-number-by-any-amount) | Brešar, Klavžar, Rall and Wash knew of no contraction raising the packing chromatic number by more than 2, and of no subdivision lowering it by more than 2; one contraction can raise it, and one subdivision can lower it, by any amount. Problem 9(i) of the 2020 survey (a drop to ⌊j/2⌋ + 1) stays open | Full result | None found; related: a graph where every subdivision lowers it by 2 (vinnor/proof-ledger) |
| 223 | [Burgarth's hidden Markov identifiability conjectures: false for the directed cycle, true for the penta-sun](#223-burgarths-hidden-markov-identifiability-conjectures-false-for-the-directed-cycle-true-for-the-penta-sun) | Directed cycle: Burgarth conjectured that S − 1 observed states are needed; the exact criterion is that no two consecutive states are hidden, so the minimum is ⌈S/2⌉ (the construction reaching ⌈S/2⌉ is by hand). Penta-sun: observing the two leaves 9 and 10 identifies every chain, as conjectured | Full result (the ⌈S/2⌉ construction by hand) | None found |
| 224 | [Evans, Greene and Van Veen's skew-symmetric Toeplitz determinant conjecture: true for every even n](#224-evans-greene-and-van-veens-skew-symmetric-toeplitz-determinant-conjecture-true-for-every-even-n) | True: for every even n and every k, the zero of det A(n,k,x) at x = 0 has order equal to the nullity of A(n,k,0) (the authors proved k ≥ (n−2)/2 and checked n ≤ 150) | Full result | None found |
| 225 | [Knuth's Hamiltonian whirlpool permutations: a linear recurrence for every number of rows](#225-knuths-hamiltonian-whirlpool-permutations-a-linear-recurrence-for-every-number-of-rows) | Answered for each fixed number of rows m: the number of m × n whirlpool permutations whose consecutive entries are adjacent satisfies a linear recurrence in n with constant coefficients (finite transfer matrix); closed forms for m ≤ 4; no joint formula in m and n | Full result (the closed forms for 3 and 4 rows by exact computation) | None found |
| 226 | [Knuth's leaper question: {1,2k}-leaper tours of (2k+1)-row boards need 12k columns](#226-knuths-leaper-question-12k-leaper-tours-of-2k1-row-boards-need-12k-columns) | True: for every k ≥ 2 the smallest n with a closed {1,2k}-leaper tour of the (2k+1) × n board is 12k, as Knuth conjectured (he had stated k = 2, and n ≥ 36 for k = 3); also 4k divides n whenever n < 4k(k+1) | Full result | None found |
| 227 | [Evans, Greene and Van Veen's nullity conjectures for symmetric Toeplitz band matrices: true for every odd k](#227-evans-greene-and-van-veens-nullity-conjectures-for-symmetric-toeplitz-band-matrices-true-for-every-odd-k) | Conjectures 6.1, 6.2, 6.4, 6.5 and 6.6 are true for every odd k (6.3 open) | Full result | None found |
| 228 | [Knuth's Fibonacci-matchings search trees: the identity is not minimal and problem 2's order is not maximal](#228-knuths-fibonacci-matchings-search-trees-the-identity-is-not-minimal-and-problem-2s-order-is-not-maximal) | No to both of Knuth's questions; exact minimum F_{n+3} + 2F_{n+1} + F_{n−1} − n − 3 for every n ≥ 2; the maximum grows exponentially faster than Knuth's order | Full result (only the exact growth constants are by hand) | None found |
| 229 | [Knuth's 1985 seminar: monotonic squares in base b are infinite exactly when b − 1 has a square factor](#229-knuths-1985-seminar-monotonic-squares-in-base-b-are-infinite-exactly-when-b--1-has-a-square-factor) | True for every b ≥ 2: infinitely many n with n and n² both b-monotonic iff p² divides b − 1 for some prime p; otherwise every solution has fewer than (b + 2)·2^{b−1} digits. The report's second sentence (which digits repeat) stays open | Full result (first sentence) | None found |
| 230 | [Kallipoliti–Mühle Conjecture 3.28: the bounced strip decomposition realizes the m-Tamari lattice](#230-kallipolitimühle-conjecture-328-the-bounced-strip-decomposition-realizes-the-m-tamari-lattice) | True for all m, n ≥ 1: the map ζ (strip decomposition, then the bouncing map) is an order isomorphism from the m-Tamari lattice onto its image under the componentwise Tamari order, with an explicit formula for every component | Full result | None found |
| 231 | [Germ order: every finite set of forbidden distances has a winner (Abrams et al. and Propp)](#231-germ-order-every-finite-set-of-forbidden-distances-has-a-winner-abrams-et-al-and-propp) | True for every finite D: a D-avoiding set that beats every other one in germ order exists; it is the unique germ-maximal D-avoiding set and is eventually periodic. An application of Blackwell's 1962 argument | Full result | None found |
| 237 | [Alternating projections can be slower than Dykstra's algorithm with the same limit](#237-alternating-projections-can-be-slower-than-dykstras-algorithm-with-the-same-limit) | No: for a wedge and a line in the plane, both methods converge to the projection onto the intersection, but MAP contracts by 676/725 per cycle and Dykstra by 81/145, so the ratio of the errors grows without bound | Full result | Related: three-set examples (GitHub, Dec 2026); none for two sets |
| 238 | [Moffat, Moursi and Wang's questions on domains of subdifferentials: not every convex set is one](#238-moffat-moursi-and-wangs-questions-on-domains-of-subdifferentials-not-every-convex-set-is-one) | No to questions (i) and (ii) for every n ≥ 2: some convex sets are not the domain or range of any maximally monotone operator; for the ball, the F_σ condition is the only obstruction | Full result | None found |
| 239 | [Knuth's leaper graphs: the diameter on the smallest connected board grows like (2 + \|t\|/r)·s](#239-knuths-leaper-graphs-the-diameter-on-the-smallest-connected-board-grows-like-2--trs) | For fixed r, the diameter of the {r,s}-leaper graph on the (r+s) × 2s board is (2 + \|t\|/r)·s + O(r), where s − r ≡ t (mod 2r), −r < t ≤ r. The exact value stays open | **Not complete:** lower bound only; the upper bound by hand | None found |
| 240 | [The closed epigraph condition does not imply Bertsekas's constraint qualification](#240-the-closed-epigraph-condition-does-not-imply-bertsekass-constraint-qualification) | No: two closed proper convex functions on ℝ² with epi f₁* + epi f₂* closed, but ∂₁f₁(0) + ∂₁f₂(0) not closed | Full result | None found |
| 241 | [Knuth's "Signed skeletons", Problem 5: for embedded 3VPs the smallest nonplanar skeleton has 14 vertices](#241-knuths-signed-skeletons-problem-5-for-embedded-3vps-the-smallest-nonplanar-skeleton-has-14-vertices) | For embedded 3VPs the answer is 14, as Knuth guessed (Heawood graph, Szilassi polyhedron). Under his definition as written, no nonplanar skeleton has 8 or fewer vertices, so K₃,₃ is unrealizable (his bet), and so are C5 and C7; 10 and 12 stay open there | **Not complete:** no Lean; by hand and exact computation | The 7-face torus step was claimed earlier (credited) |
| 242 | [Shadow Douglas–Rachford: the step-size bound 1/(3L) is sharp](#242-shadow-douglasrachford-the-step-size-bound-13l-is-sharp) | The conjectured extension to λ < 1/(2L) is false: for every λ > 1/(3L), skew linear operators on ℝ² make the iterates diverge. At λ = 1/(3L) they still do not converge | Full result (Lean for L = 1; general L by scaling) | None found |
| 244 | [The weak gap condition for discrete low-discrepancy partitions fails: a small certified counterexample](#244-the-weak-gap-condition-for-discrete-low-discrepancy-partitions-fails-a-small-certified-counterexample) | No partition of the positive integers into sets of densities (2/11, 4/11, 5/11) keeps every gap within 1 (weak sense) of its ideal length. The answer already follows from Liu–Reis Prop. 5 (computer); ours is a small Lean-certified example plus a classification for denominators ≤ 10 | Full result (small) | Implied earlier by Liu–Reis 2025 (credited) |
| 246 | [Mühle's Conjecture 7.1: the interval polynomial of the shuffle lattices](#246-mühles-conjecture-71-the-interval-polynomial-of-the-shuffle-lattices) | True: $`G_{n-1,1}(x,y)=(x+y+1)^{n-2}(x^2+y^2+1+(n+1)(xy+x+y))`$, and a formula for every $`G_{k,l}`$ | Conjecture 7.1 in full; the general formula for all k, l by hand | We found no earlier proof; the l = 1 case may be folklore |
| 247 | [Bollobás, Leader and Walters: an explicit Borel set in the plane where neither player can draw the race to a point](#247-bollobás-leader-and-walters-an-explicit-borel-set-in-the-plane-where-neither-player-can-draw-the-race-to-a-point) | Yes: with explicit co-countable sets A and B their two-arc space is a G\_δ subset of the plane, and neither player has a drawing strategy | Full result for the race game; the two-lions space by hand | We found no earlier answer |
| 248 | [Fang–Mühle–Novelli Conjecture 7.2: cover enumerator of the type-B parabolic Tamari lattices](#248-fangmühlenovelli-conjecture-72-cover-enumerator-of-the-type-b-parabolic-tamari-lattices) | Yes: for α = (t,1,…,1) the cover enumerator is Σ_k C(n−t,k) C(n+t,k) x^k, so \|H_α(231)\| = C(2n, n−t) | Full result | We found no earlier proof |
| 249 | [Codenotti and Santos: a rational hollow 3-simplex with a lattice vertex and width 25/8](#249-codenotti-and-santos-a-rational-hollow-3-simplex-with-a-lattice-vertex-and-width-258) | Yes: conv{0, (−9,−26,4)/8, (9,−13,−3)/8, (16,−14,23)/8} is hollow with lattice width 25/8 > 3 | Full result (the 24-dimensional corollary is by hand) | We found no earlier answer |
| 250 | [Fang–Mühle–Novelli: the type-D Catalan count for TamB(0,1,…,1,2)](#250-fangmühlenovelli-the-type-d-catalan-count-for-tamb0112) | Yes: \|H_α(231)\| = C(2n,n) − C(2n−2,n−1) = (3n−2)/n · C(2n−2,n−1) for α = (0,1,…,1,2) | Full result | We found no earlier proof |
| 251 | [McConville: generalized SB-labellings, a crosscut-simplicial lattice with none, and meet-semidistributive lattices always have one](#251-mcconville-generalized-sb-labellings-a-crosscut-simplicial-lattice-with-none-and-meet-semidistributive-lattices-always-have-one) | Two theorems: a 10-element crosscut-simplicial lattice has no (SB1)+(SB2′) labelling (smallest by a computer search, not in Lean); every finite meet-semidistributive lattice has one | Full result | We found no earlier answer; the labelling itself is standard (Barnard, Reading) |
| 252 | [Zara's experimental observation: the largest ℓ1-segment in S_n is attained at w_n](#252-zaras-experimental-observation-the-largest-ℓ1-segment-in-s_n-is-attained-at-w_n) | Yes: for every n and u ∈ S_n, #[id, u] ≤ #[id, w_n], which Zara showed is a Genocchi number | Full result | We found no earlier proof |
| 253 | [Borisov, Dickinson and Hastings: nine distances determine a convex cube](#253-borisov-dickinson-and-hastings-nine-distances-determine-a-convex-cube) | Their 10 distances are not best possible: 9 vertex distances determine the cube among convex hexahedra with the cube's combinatorics. Only the distance half is answered; whether 8 distances can work, and whether their 9 mixed measurements are best possible, stay open | Full result | We found no earlier proof |
| 254 | [Sinkovic: the inertia bound is tight for the Paley graph on 13 vertices](#254-sinkovic-the-inertia-bound-is-tight-for-the-paley-graph-on-13-vertices) | Already answered in the journal version of the paper (Sinkovic 2018): P(13) has an optimal weight matrix. Here: a Lean check with a different explicit integer matrix (10 positive, 3 negative eigenvalues) | Full result | **Answered earlier, in the journal version** |
| 255 | [Athanasiadis and Roichman: an absolute order on cosets that is not graded](#255-athanasiadis-and-roichman-an-absolute-order-on-cosets-that-is-not-graded) | Yes, such a subgroup exists: W = S₅ with H generated by a 5-cycle (in Lean, answers the question in full). Extras: a smaller example in B₃ (computed) and every odd n ≥ 5 (by hand), not in Lean | Full result | We found no earlier proof |
| 257 | [Borodin, Diaconis and Fulman's question: the carries kernels have real eigenvalues in every base](#257-borodin-diaconis-and-fulmans-question-the-carries-kernels-have-real-eigenvalues-in-every-base) | Yes: for every base b and size n the eigenvalues are real and lie in [0, 1) | Full result | The real-rootedness step is known (Jochemko 2018, Prop. 3.4); ours is the link and the Lean proof |
| 259 | [Bauschke, Bùi and Wang's Open Problem 3.4: monotonicity can be dropped from the characterization of projectors](#259-bauschke-bùi-and-wangs-open-problem-34-monotonicity-can-be-dropped-from-the-characterization-of-projectors) | Yes: if ½‖x − Tx‖² is Gâteaux differentiable with gradient x − Tx, then T is monotone and T is the projector onto Fix T | Full result | We found no earlier answer |
| 260 | [Bauschke, Bùi and Wang's problem P1: FISTA's function values always converge to inf h](#260-bauschke-bùi-and-wangs-problem-p1-fistas-function-values-always-converge-to-inf-h) | Yes: h(x_n) → inf h under only the parameter condition, with no minimizer needed and inf h possibly −∞ | Full result | We found no earlier proof |
| 261 | [Kandić and Vavpetič's Question 5.8: restriction to an open set need not be order continuous](#261-kandić-and-vavpetičs-question-58-restriction-to-an-open-set-need-not-be-order-continuous) | Yes: a functionally Hausdorff topology on ℝ² and a net with supremum 1 whose restrictions to an open set have supremum 0; plus a characterization | Full result | We found no earlier answer |
| 262 | [Bauschke, Wang and Wylie's Gauss–Seidel iteration for the resolvent average converges](#262-bauschke-wang-and-wylies-gaussseidel-iteration-for-the-resolvent-average-converges) | Yes: Fix T = S for every m, and the iteration converges whenever S ≠ ∅ (weakly in Hilbert space) | **Not complete:** Fix T = S and convergence in finite dimensions in Lean; weak convergence in Hilbert space by hand | We found no earlier proof |
| 264 | [Nutini et al.'s open problem: the GS-q rule contracts by 1 − µ1/L at every step](#264-nutini-et-als-open-problem-the-gs-q-rule-contracts-by-1--µ1l-at-every-step) | Yes: for any separable convex g_i, one GS-q step gives F(x⁺) − F* ≤ (1 − µ1/L)(F(x) − F*) | Full result | We found no earlier proof |
| 266 | [Borisov, Dickinson and Hastings: six measurements never determine a regular hexagon](#266-borisov-dickinson-and-hastings-six-measurements-never-determine-a-regular-hexagon) | No: for each of the C(120,6) choices of six simple measurements there is a non-congruent (even strictly convex) hexagon with the same values | **Not complete (computer-assisted):** exhaustive enumeration plus 40-digit Newton–Kantorovich certificates; no Lean | We found no earlier answer |
| 267 | [Drusvyatskiy–Ioffe: quadratic growth without subregularity of the subdifferential, for a C¹ semialgebraic function](#267-drusvyatskiyioffe-quadratic-growth-without-subregularity-of-the-subdifferential-for-a-c¹-semialgebraic-function) | The converse of "subregularity ⇒ quadratic growth" still fails for a C¹ semialgebraic function on ℝ² (its gradient is even locally Lipschitz, by hand); for C² it is true (Rebjock–Boumal) | Full result, stated with the gradient (a C¹ function's subdifferential is its gradient); the C^{1,1} claim is by hand | A nonsmooth semialgebraic counterexample was already known (Josz–Ouyang 2026), and a discontinuous one (Liu–Pan) |
| 268 | [Guglielmi, Gürbüzbalaban, Mitchell and Overton: the real stability radius ODE can converge to a static point](#268-guglielmi-gürbüzbalaban-mitchell-and-overton-the-real-stability-radius-ode-can-converge-to-a-static-point) | Yes, from an open set of starting points, with a simple, unique rightmost eigenvalue along the way | Full result | We found no earlier answer |

Physics results, described in their [own section](#physics):

| # | Result | Answer | Lean coverage | Earlier claims |
|---|---|---|---|---|
| 53 | [Telling noisy quantum states apart](#53-telling-noisy-quantum-states-apart) | Conjecture proved, in every finite dimension | Full result | Confirmed numerically by others in 2021; no earlier exact proof found |
| 54 | [Probe states for a one-qubit detector](#54-probe-states-for-a-one-qubit-detector) | Conjecture false | Full result | Underlying geometry known since 1990 |
| 55 | [Correlations in time and Tsirelson's bound](#55-correlations-in-time-and-tsirelsons-bound) | One conjecture proved, one false | Full result | None found (journal version not read) |
| 56 | [Telling qutrit SIC measurements apart](#56-telling-qutrit-sic-measurements-apart) | Conjecture proved | **Not complete:** assumes one published theorem | None found |
| 57 | [Bound entanglement as a measurement resource](#57-bound-entanglement-as-a-measurement-resource) | Partial: conjecture proved for a natural class of states; within 3.5% for all | All three statements proved | None found |
| 58 | [Entanglement in dual-unitary circuits](#58-entanglement-in-dual-unitary-circuits) | Partial: false as written; eigenvalue version proved in part | **Not complete:** the eigenvalue version of part (i) in full; everything about almost all W by hand | None found |
| 59 | [A layer invisible from both sides](#59-a-layer-invisible-from-both-sides) | Conjecture false | Counterexample in full; that there are infinitely many is by hand | None found (journal version not read) |
| 60 | [Exclusive events in quantum logic](#60-exclusive-events-in-quantum-logic) | Both conjectures false | Full result | None found |
| 67 | [The output of a hysteresis model](#67-the-output-of-a-hysteresis-model) | Conjectured formula proved | Full result | None found (a related thesis partly read) |
| 68 | [Bodies chasing each other on a figure-eight](#68-bodies-chasing-each-other-on-a-figure-eight) | Conjectured motions and constants proved; independence of the constants open | Full result | None found (journal version not read) |
| 69 | [An identity in a quantum field theory](#69-an-identity-in-a-quantum-field-theory) | Identity proved for every N ≥ 2 | Full identity; not the physics behind it | None found (journal version not read) |
| 70 | [Conserved quantities of relativistic particles](#70-conserved-quantities-of-relativistic-particles) | Conjectured formulas proved for every number of particles | Full result | None found (journal version not read) |
| 72 | [Eigenvectors of products of random matrices](#72-eigenvectors-of-products-of-random-matrices) | Conjectured formula proved for every size and number of matrices | **Not complete:** main part; one known first step by hand | None found |
| 73 | [Dimers with two empty boundary sites](#73-dimers-with-two-empty-boundary-sites) | Conjecture proved for every even square | Full conjecture | None found |
| 74 | [Magnets where each spin feels half its neighbours](#74-magnets-where-each-spin-feels-half-its-neighbours) | Conjecture proved, with a full classification | Full result | None found |
| 80 | [Low moments of a conserved tensor](#80-low-moments-of-a-conserved-tensor) | Conjecture proved in every dimension | Full result | None found |
| 81 | [Fluctuations in ensembles of small heat machines](#81-fluctuations-in-ensembles-of-small-heat-machines) | Conjectured bound disproved | Full counterexamples, starting from the paper's model | None found |
| 82 | [Time spent against the second law](#82-time-spent-against-the-second-law) | Conjecture disproved | Full counterexample | None found |
| 83 | [Balanced gain and loss](#83-balanced-gain-and-loss) | Two conjectures disproved, the second only with point interactions | Full counterexamples | None found |
| 84 | [Where a random search should restart](#84-where-a-random-search-should-restart) | Expectation confirmed, with the exact optimum for bell-shaped targets | Full result | **Main part claimed earlier, twice** |
| 85 | [The majority-vote model on a ring](#85-the-majority-vote-model-on-a-ring) | Conjecture proved for every n ≥ 3 | Full result | None found |
| 86 | [Random walks on networks](#86-random-walks-on-networks) | True without degree correlations, false in general | Full result, starting from the paper's formula | None found |
| 87 | [A list of conformal field theories](#87-a-list-of-conformal-field-theories) | The list is complete | Full result | None found |
| 88 | [Degree growth of lattice KdV reductions](#88-degree-growth-of-lattice-kdv-reductions) | All four conjectures proved | Full result | None found |
| 89 | [A repeating singularity in the DTKQ equation](#89-a-repeating-singularity-in-the-dtkq-equation) | Conjecture proved | Full conjecture | None found |
| 111 | [The affine E8 frieze has a quantity of period 2](#111-the-affine-e8-frieze-has-a-quantity-of-period-2) | Conjecture proved | Full conjecture | None found |
| 112 | [A formula for the affine E7 frieze](#112-a-formula-for-the-affine-e7-frieze) | Conjectured formula proved | Full conjecture | None found; the period-2 property was already known |
| 113 | [Linear relations in a family of discrete Painlevé type](#113-linear-relations-in-a-family-of-discrete-painlevé-type) | Conjecture proved for every N ≥ 3 | Full conjecture | None found |
| 114 | [Where a recut polygon collapses](#114-where-a-recut-polygon-collapses) | True for odd m; false as printed for even m, and corrected | Full result | None found |
| 125 | [A scattering amplitude formula for all k and n](#125-a-scattering-amplitude-formula-for-all-k-and-n) | Conjectured formula proved | Full conjecture | None found (two citing works not read) |
| 126 | [Planar poles at the minimal kinematics](#126-planar-poles-at-the-minimal-kinematics) | Conjecture proved (companion of 125) | Full conjecture | None found; the first step of the proof was already known |
| 127 | [A column sum rule for webs of gluons](#127-a-column-sum-rule-for-webs-of-gluons) | Conjecture proved for every web | Full conjecture | None found; two families were already known |
| 130 | [Dressians of point configurations are too big](#130-dressians-of-point-configurations-are-too-big) | Two of the three claims disproved from 11 points on; the third stays open | Full counterexample to the two claims | None found |
| 131 | [Quiver A-polynomials are tempered](#131-quiver-a-polynomials-are-tempered) | Conjecture proved | Full conjecture | None found; the main mechanism was already known |
| 132 | [How long a black hole horizon takes to form](#132-how-long-a-black-hole-horizon-takes-to-form) | Conjecture disproved in the closed case | Full counterexample | None found for the closed case |
| 133 | [Hair outside a black hole's light ring](#133-hair-outside-a-black-holes-light-ring) | Conjecture disproved for the paper's general assumptions | Full counterexample | **The idea that it is false was already public**, without a proof |
| 140 | [Light can circle closer to a black hole than expected](#140-light-can-circle-closer-to-a-black-hole-than-expected) | Bound fails without the extra assumption (a counterexample) | Full counterexample | None found |
| 141 | [How close light can circle a black hole](#141-how-close-light-can-circle-a-black-hole) | Bound proved in spherical symmetry, in every dimension from 4 on | Full theorem; that it is sharp is in Lean for dimension 4 only | None found |
| 161 | [A 2007 energy bound for relativistic bosons fails](#161-a-2007-energy-bound-for-relativistic-bosons-fails) | Conjectured bound and its partial proofs fail for every N ≥ 3 | **Not complete:** Part A in full; Part B with two standard steps by hand | None found |
| 162 | [Zero-energy states of a supersymmetric spin-1/2 fermion chain](#162-zero-energy-states-of-a-supersymmetric-spin-12-fermion-chain) | Conjecture proved for every even L, in two families of sectors | **Not complete:** the cohomology classes in full; the step to zero-energy states by hand | None found |
| 163 | [Amplitude regions and non-crossing chord diagrams for every p](#163-amplitude-regions-and-non-crossing-chord-diagrams-for-every-p) | Region part of Conjecture 7.3 proved for every p; conjectured closed form proved | Full result for the region part | None found; p = 4 was proved by Giménez Umbert and Yeats |
| 169 | [Tadpole contact terms of the inverse KLT integrand](#169-tadpole-contact-terms-of-the-inverse-klt-integrand) | Conjectures (4.57) and (4.58) proved | Full result for (4.57); (4.58) proved by hand | None found |
| 173 | [The stringy recursion for the inverse KLT kernel holds for all n](#173-the-stringy-recursion-for-the-inverse-klt-kernel-holds-for-all-n) | Recursion observed to n = 10 proved for all n | **Not complete:** proved for Mizera's published diagram formula; its equality with the inverse KLT kernel is cited | None found |
| 174 | [The open entries in a review's fidelity tables all hold](#174-the-open-entries-in-a-reviews-fidelity-tables-all-hold) | Every "?" entry for F\_N, F\_C and F\_A proved | Full result | None found; methods close to Miszczak et al. 2009; the F\_AM entry follows from Hästö 2002 |
| 188 | [Extremal theories for three-dimensional gravity: no Monster symmetry for 2 ≤ k ≤ 8 and no Baby Monster symmetry at c = 72](#188-extremal-theories-for-three-dimensional-gravity-no-monster-symmetry-for-2--k--8-and-no-baby-monster-symmetry-at-c--72) | Witten's speculation of Monster symmetry "for all k" fails for 2 ≤ k ≤ 8; his suggested Baby Monster symmetry at k\* = 6 fails | **Not complete:** everything in Theorem A except the published theorems it cites; for Theorem B, only the finite last step | None found for k ≥ 3 or for the Baby Monster; k = 2 and k\* = 4 are Gaiotto's |

Computer science results, described in their [own section](#computer-science):

| # | Result | Answer | Lean coverage | Earlier claims |
|---|---|---|---|---|
| 90 | [Entropy of one-letter languages](#90-entropy-of-one-letter-languages) | Conjecture proved | Full conjecture | None found |
| 91 | [A second cycle through given vertices](#91-a-second-cycle-through-given-vertices) | Two conjectures proved | Full conjectures; the use for an algorithm by hand | None found |
| 92 | [Codes for magnetic recording](#92-codes-for-magnetic-recording) | Conjecture proved for any number of errors | Full conjecture | None found |
| 93 | [Subtraction games with a score](#93-subtraction-games-with-a-score) | Conjecture proved | Full conjecture | None found |
| 94 | [Shortest unique substrings](#94-shortest-unique-substrings) | Conjecture disproved | Full counterexamples | None found |
| 95 | [Sets that correct erasures](#95-sets-that-correct-erasures) | Partial: a better lower bound, conjecture open | Full lower bound; the exact values up to r = 6 by computer | None found |
| 96 | [Stopping redundancy of MDS codes (Schwartz–Vardy)](#96-stopping-redundancy-of-mds-codes-schwartzvardy) | Conjecture proved for all linear MDS codes | Full conjecture | **Claimed earlier by others** |
| 97 | [Stopping redundancy and single-exclusion numbers (Han–Siegel)](#97-stopping-redundancy-and-single-exclusion-numbers-hansiegel) | Conjecture proved for all linear MDS codes | Full conjecture | **Claimed earlier by others** |
| 98 | [Growth of the single-exclusion number](#98-growth-of-the-single-exclusion-number) | Question answered: a different constant from the one suggested | **Not complete:** lower bound only; the upper bound by hand | None found; **the link to codes was claimed earlier by others** |
| 110 | [A pivot rule that cannot visit every corner of a cube](#110-a-pivot-rule-that-cannot-visit-every-corner-of-a-cube) | Conjecture proved for the one rule left open | Full result | None found |
| 115 | [Fair division with a priority order](#115-fair-division-with-a-priority-order) | Yes for up to two agents, no for three or more | Full result | None found |
| 116 | [Boolean patterns in tables and their lattices](#116-boolean-patterns-in-tables-and-their-lattices) | Conjecture true for k ≥ 3, false for k = 1 and 2 | Full result | None found (a related thesis could not be opened) |
| 117 | [Codes whose trace code is as large as possible](#117-codes-whose-trace-code-is-as-large-as-possible) | Conjecture proved | Full result | None found |
| 118 | [Small graphs where every flip makes a cycle](#118-small-graphs-where-every-flip-makes-a-cycle) | Both questions answered with 15 vertices | Full result; that 15 is the minimum is by computer | None found; the flip conjecture was already refuted by others |
| 119 | [Best responses that go round in circles](#119-best-responses-that-go-round-in-circles) | Termination claim false | Full counterexample | None found |
| 120 | [A chocolate-bar game with even slope](#120-a-chocolate-bar-game-with-even-slope) | Conjecture proved | Full conjecture | None found for the full statement; special cases by others |
| 121 | [Shortening words by removing a repeat](#121-shortening-words-by-removing-a-repeat) | Conjecture proved, with a slightly better bound | Full result | None found |
| 122 | [Pure LCD codes over fields of even size](#122-pure-lcd-codes-over-fields-of-even-size) | Conjecture proved for codes with minimum distance at least 2 and k < n | Full result for these codes | None found; conditional results by others |
| 123 | [A linear program for dots in a triangle](#123-a-linear-program-for-dots-in-a-triangle) | Conjecture proved for every n | Full conjecture | None found; upper bound and one third of the cases are the authors' |
| 124 | [Eliminating strategies by regret takes longer than guessed](#124-eliminating-strategies-by-regret-takes-longer-than-guessed) | Conjecture false for pure strategies | Full counterexamples, for every size | None found |
| 134 | [The Z-channel sphere packing bound for every radius](#134-the-z-channel-sphere-packing-bound-for-every-radius) | Conjecture proved | Full conjecture | None found |
| 164 | [The exact gap number of the Johnson incidence graphs](#164-the-exact-gap-number-of-the-johnson-incidence-graphs) | Open problem answered (no): γ₂ = √3, and γ_p = 3^(1/p) for 1 ≤ p ≤ 2 | Full result for γ₂ and γ_p; the exact value for each graph by hand | None found; γ₂ ≥ √3 is the authors' |
| 165 | [A rook problem from cyclic convolutional codes is Hall's 1952 theorem](#165-a-rook-problem-from-cyclic-convolutional-codes-is-halls-1952-theorem) | Solvable for every k ≤ n − 1 (restatement of Hall 1952) | Full result | None found; Hall's theorem is classical |
| 170 | [The Dual Integrality conjecture for causal bounds is false](#170-the-dual-integrality-conjecture-for-causal-bounds-is-false) | Conjecture disproved (both halves) | Full counterexample | None found |
| 175 | [Three improper Gaussian process kernels are valid in every dimension](#175-three-improper-gaussian-process-kernels-are-valid-in-every-dimension) | Conjecture proved for the Smooth Walk, Gaussian Walk and Matérn Walk kernels, and for a general class | Full result | None found; the method is Schoenberg's |
| 176 | [The log factor in an episode-count lemma is not needed](#176-the-log-factor-in-an-episode-count-lemma-is-not-needed) | Conjecture proved for fixed λ and ω, with the optimal power; false with one constant for all λ | **Not complete:** the lemma and conjecture in full; the consequence for the algorithm by hand | None found |
| 177 | [A strongly regular semilattice without the ideal-extension property](#177-a-strongly-regular-semilattice-without-the-ideal-extension-property) | Conjecture disproved: the Fano plane with a bottom element (and every PG(2, q)) | Full counterexample for the Fano plane; PG(2, q) by hand | None found |
| 178 | [Three open cases of toric surface codes over F8 are monomially equivalent](#178-three-open-cases-of-toric-surface-codes-over-f8-are-monomially-equivalent) | Conjecture 1.1 of Luo–Yau–Zhang–Zuo proved; two open dimension-7 cases settled | Full result | None found; the method (exponents modulo q − 1) is elementary |
| 180 | [Optimal Kamada–Kawai layouts: the 2D conjecture fails in every dimension, and the diameter is below 18D](#180-optimal-kamadakawai-layouts-the-2d-conjecture-fails-in-every-dimension-and-the-diameter-is-below-18d) | 2D conjecture of Demaine–Hesterberg–Koehler–Lynch–Urschel false in every dimension; their O(D log log D) bound improved to below 18D in every dimension | Full result | None found |
| 189 | [Random Fourier features need far fewer samples on bounded data than conjectured](#189-random-fourier-features-need-far-fewer-samples-on-bounded-data-than-conjectured) | Conjecture of Avron, Kapralov, Musco, Musco, Velingker and Zandieh (ICML 2017) that about n/λ classical random Fourier features are needed even on bounded domains: false, the true rate is exp(Θ(log N / log log N)) | Full result | None found |
| 190 | [SINR minimum principle holds exactly when α ≥ d − 2](#190-sinr-minimum-principle-holds-exactly-when-α--d--2) | Kantor–Lotker–Parter–Peleg (FOCS 2015): the strong minimum principle holds for every α > d − 2, so for every α in the plane (their open problem); the principle holds for all networks exactly when α ≥ d − 2, so their Theorem 3.1 (α = 2, any d) fails for d ≥ 5; likewise their no-free-hole conjecture (STOC 2011) holds exactly when α ≥ d − 2 | Full result (the strong form at α = d − 2 is by hand) | None found |
| 191 | [Opinion formation games: the price of anarchy of Eulerian graphs is exactly Δ + 1](#191-opinion-formation-games-the-price-of-anarchy-of-eulerian-graphs-is-exactly-δ--1) | Bindel–Kleinberg–Oren (FOCS 2011): their Δ + 1 bound is exact for every Δ, so Eulerian graphs with price of anarchy above 2 exist | Full | None found |
| 192 | [Mixtures of k Plackett–Luce models are identifiable with 2k alternatives](#192-mixtures-of-k-plackettluce-models-are-identifiable-with-2k-alternatives) | Conjecture of Zhao–Piech–Xia proved for every k: identifiable exactly when there are at least 2k alternatives | Full result | None found |
| 207 | [LexCycle is not polynomially bounded on connected cocomparability graphs, and the Dusart–Habib conjecture is false](#207-lexcycle-is-not-polynomially-bounded-on-connected-cocomparability-graphs-and-the-dusarthabib-conjecture-is-false) | No: LexCycle is not bounded by any polynomial on connected cocomparability graphs; for every k ≥ 3 a graph on 4k + 2 vertices has sweep period exactly 4k, and a 10-vertex graph already gives period 4 | Full result (the family, the polynomial lower bound and the 10-vertex example in Lean; only the sharper rate exp((1/2 − o(1))√(n ln n)) is by hand; the enumeration facts by computer) | None found |
| 217 | [LexBFS⁺ sweeps on trees and split graphs: two questions of Charbit, Habib, Mouatadid and Naserasr](#217-lexbfs-sweeps-on-trees-and-split-graphs-two-questions-of-charbit-habib-mouatadid-and-naserasr) | Trees: yes, from every start σ₅ = σ₃, so LexCycle = 2 (index 3 sharp; the 2017 claim σ₄ = σ₂ is false). Split graphs: no, and LexCycle is unbounded: for every k ≥ 16 a connected split graph on 3k vertices has a sweep cycle of length exactly 4k | Full result | The authors claimed the tree case in 2017 (arXiv v1, Theorem 8) and withdrew it by 2022 |
| 232 | [Tolerance Schelling games on regular graphs need not have an equilibrium](#232-tolerance-schelling-games-on-regular-graphs-need-not-have-an-equilibrium) | No for regular graphs: a 6-regular graph on 10 vertices has no equilibrium for every tolerance vector [1, t1, t2] with 1 + t2 < 2t1 and t1 < 1; grids stay open | Full result | None found |
| 233 | [Swap Schelling games: stable placements are guaranteed exactly when τ ≤ 1/2](#233-swap-schelling-games-stable-placements-are-guaranteed-exactly-when-τ--12) | For every τ > 1/2 some connected graph has no stable placement in the two-type swap game, so existence on every graph holds exactly when τ ≤ 1/2 (refutes Chauhan et al.'s conjecture for swap games; proves the two-type swap case of Echzell et al.'s Conjecture 1) | Full result | Earlier corrections for τ in (2/3, 1] credited |
| 234 | [Jump Schelling games: no stable placement for any τ > 1/2](#234-jump-schelling-games-no-stable-placement-for-any-τ--12) | One 9-vertex two-type jump game has no stable placement for every τ > 1/2 (known before only for τ in (3/4, 1]); τ ≤ 1/2 stays open | Full result | Earlier examples for τ in (3/4, 1] credited |
| 235 | [A planar forbidden minor for the quadruplet LP relaxation](#235-a-planar-forbidden-minor-for-the-quadruplet-lp-relaxation) | An explicit planar 7-vertex graph S7 on which LP+L4 is not tight, so the minimal forbidden minors include a planar graph on at most 7 vertices besides K5; S7 is not claimed to be minimal | **Not complete:** the certificate only; planarity, treewidth, no K5 minor and the minor analysis by hand and computation | Planar non-tight grids claimed earlier (credited) |
| 236 | [Nesterov's method is unstable on switching quadratics once κ > 17.06](#236-nesterovs-method-is-unstable-on-switching-quadratics-once-κ--1706) | Conjecture confirmed: with fixed parameters α = 1/L, β = (√κ−1)/(√κ+1), switching 1-D quadratics with a common minimiser make the iterates grow geometrically for every κ > 17.06 | Full result for κ ≥ 18; the exact threshold and the growth rate by hand | Heavy-ball analogue credited |
| 243 | [Hedonic diversity games: two types of single-peaked preferences do not guarantee a non-empty core](#243-hedonic-diversity-games-two-types-of-single-peaked-preferences-do-not-guarantee-a-non-empty-core) | False: a 10-agent game (8 red, 2 blue) where every agent has one of two single-peaked orders has no core stable partition | Full result | None found |
| 245 | [Modified Schelling games need not have an equilibrium, for any number of types k ≥ 2](#245-modified-schelling-games-need-not-have-an-equilibrium-for-any-number-of-types-k--2) | No: for every k ≥ 2 there is a modified Schelling jump game with k types and no equilibrium. The smallest two-type example has 7 vertices with 3 + 3 agents | Full result | None found |
| 256 | [Network allocation games: a tree with no 1-jump-stable allocation](#256-network-allocation-games-a-tree-with-no-1-jump-stable-allocation) | No: on the 8-vertex double star, 5 identical agents with u(2) > u(0) > u(1) > u(3) have no 1-jump-stable allocation | Full result | We found no earlier proof |
| 258 | [Distance preservation games on a path: "at least" distances can rule out jump stability](#258-distance-preservation-games-on-a-path-at-least-distances-can-rule-out-jump-stability) | No: on the 5-vertex path, three agents with cyclic "at least 3" distances have no jump-stable allocation | Full result | We found no earlier proof |
| 263 | [Weighted-median opinion dynamics with different prejudices need not converge](#263-weighted-median-opinion-dynamics-with-different-prejudices-need-not-converge) | No: a 4-agent period-2 cycle under the paper's cohesive-set condition, also with symmetric doubly stochastic W | Full result (the positive self-weight proposition is by hand) | We found no earlier claim |
| 265 | [Garg et al.'s Iterative Local Voting: Model A need not reach the social optimum, but its limits are directional equilibria](#265-garg-et-als-iterative-local-voting-model-a-need-not-reach-the-social-optimum-but-its-limits-are-directional-equilibria) | No for the social optimum (every p ≠ 2); yes for the directional-equilibrium conjecture at interior regular points | Full result (which utilities are regular is by hand) | We found no earlier claim |

## The results

### 1. Wild-matching Ramsey numbers of cycles
Folder: [wild-ramsey](wild-ramsey)

- **Question.** Crawford, Dawkins, Heath, Henderschedt and Schwieder, *Wild-matching Ramsey numbers*, [arXiv:2612.40025](https://arxiv.org/abs/2612.40025) (2026). For cycles C_s and C_t with s ≥ 5 they give only a lower bound for the wild-matching Ramsey number r_M(C_s, C_t).
- **Result.** r_M(C_5, C_t) = t + 1 for every t ≥ 5 ([proof](wild-ramsey/C5_vs_Ct.md)), and r_M(C_6, C_t) = t + 1 for every t ≥ 7 ([proof](wild-ramsey/C6_vs_Ct.md)). The lower bounds are theirs.
- **How it is proved.** By hand for t ≥ 12 (C_5) and t ≥ 13 (C_6). The smaller cases were found with a SAT solver and are now also proved in Lean.
- **Lean.** The full result is checked, including both bounds. The small cases, first found with a SAT solver, are proved again with decision trees that Lean checks itself.
- **Earlier claims. Claimed earlier, by a few hours.** H. C. Jung, "Wild-Matching Ramsey Numbers: Conjecture 2.2 for K3, Exact C4 Values, and Long Cycles" ([Zenodo 25630507](https://zenodo.org/records/25630507), 25 December 2026), states both values given here, and the value for every pair of cycles in which one is long enough compared with the other. It was posted on the day this proof was found, some hours earlier. We read the abstract, not the proof. The proof here was found separately and is checked in Lean.

### 2. Subcubic spanning trees under an Ore-type condition
Folder: [ore-subcubic-trees](ore-subcubic-trees) · [Proof](ore-subcubic-trees/proof.md)

- **Question.** Wang and Wu, *Subcubic spanning trees with a prescribed set of odd-degree vertices*, [arXiv:2612.41223](https://arxiv.org/abs/2612.41223) (2026), Question 4.2. They ask whether an extra degree assumption in their theorem can be dropped.
- **Result.** Yes. Let G have n ≥ 2 vertices, with d(x) + d(y) ≥ n + 1 for all distinct nonadjacent x and y. Then for every nonempty vertex set S of even size, G has a spanning tree with degree 1 or 3 at each vertex of S and degree 2 everywhere else.
- **Depends on.** Sections 2 and 3 of the Wang–Wu paper, itself an unreviewed preprint when this was written.
- **Lean.** Not complete. Lean checks only the insertion lemma and some counting steps. The theorem as a whole is **not** checked in Lean.
- **Earlier claims. Claimed on the same day, some hours earlier.** [JuryBu/swarm_math](https://github.com/JuryBu/swarm_math/tree/main/results/348_wang_wu_2612_41223_subcubic_spanning_ore_q42) (commit dated 25 December 2026, 16:59 UTC) gives a written proof that the answer is yes for all n ≥ 2. [nogueira6767/math-results](https://github.com/nogueira6767/math-results/tree/main/odd-degree-spanning-trees) (commit dated 25 December 2026, 23:36 UTC) states the same and includes a Lean proof. The proof here was found on the evening of 25 December (UTC) and published on 26 December. [ZackaryLoevseth/prescribed-odd-vertices-lean](https://github.com/ZackaryLoevseth/prescribed-odd-vertices-lean) added another complete Lean proof later on 26 December. We read the statements, not the proofs, and did not compile the Lean files. The proof here was found separately.

### 3. Algebraic connectivity and far-apart vertices
Folder: [algebraic-connectivity-eccentricity](algebraic-connectivity-eccentricity) · [Proof](algebraic-connectivity-eccentricity/proof.md)

- **Question.** Barrett, Evans, Hall and Kempton, *New conjectures on algebraic connectivity and the Laplacian spread of graphs*, [arXiv:2201.04225](https://arxiv.org/abs/2201.04225) (2022), Conjecture 1. It gives a lower bound for the algebraic connectivity of a graph in terms of the number of vertices of eccentricity at least 3.
- **Result.** The conjecture is true (Theorem 1). For connected graphs with at least one such vertex, the graphs attaining the bound are also described exactly (Theorem 2).
- **Lean.** Both theorems are fully checked, using the definitions and statement from [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures).
- **Earlier claims. Claimed earlier.** Z. He, "Algebraic connectivity from eccentricity counts: a quadratic bound and balanced minimizers" ([Zenodo 25123330](https://zenodo.org/records/25123330), 12 December 2026), states the same bound, and also the exact minimum and the graphs attaining it when 2 to n − 2 vertices are far-apart ones. Zenodo deleted the record as spam on 18 December. We read the statements in the [paper](https://github.com/eli3360593302-hue/published-preprints/blob/main/papers/n1212-p02-37080-eccentricity-fiedler-cut-minimum/v1.0/Algebraic%20connectivity%20from%20eccentricity%20counts%20-%20a%20quadratic%20bound%20and%20balanced%20minimizers.pdf), not its proofs. Theorem 1 is the same bound. The proof here was found separately and is checked in Lean. [Gausz/behk-conjecture1](https://github.com/Gausz/behk-conjecture1) had earlier checked the bound by computer for n ≤ 12 and conjectured the equality case. [Presencis-com/formal-proofs](https://github.com/Presencis-com/formal-proofs) (23 December 2026) also has a Lean proof of the conjecture for all n ≥ 2. We read its statement and did not compile it.

### 4. Cops and Attacking Robbers ratios
Folder: [cops-attacking-robbers-ratios](cops-attacking-robbers-ratios) · [Proof](cops-attacking-robbers-ratios/proof.md)

- **Question.** Brendle, Lacaze-Masmonteil and Ueckerdt, *The game of Cops and Attacking Robbers: when the cops need backup*, [arXiv:2612.35905](https://arxiv.org/abs/2612.35905) (2026), Question 7.3. Here c(G) is the usual cop number, and cc(G) is the cop number when the robber can attack. They ask whether the ratios cc(G)/c(G) are dense in [1, 2].
- **Result.** A stronger, exact form: the ratios are exactly the rational numbers in [1, 2]. For all k ≥ 2 and 1 ≤ j ≤ k − 1 there is a connected graph with c = k and cc = k + j.
- **Depends on.** The hand proof uses the source paper's proof that its graphs have no 4-cycle, and its Theorem 3.8 for ratio 2. The Lean proof does not depend on either.
- **Lean.** The full result is checked, with both games defined from scratch and nothing taken from the source paper.
- **Earlier claims.** The density question itself was **already answered** in two GitHub write-ups: `pranavbijwe/brendle-cops-attacking-robbers-dense-ratios` and `blakestone-x/math`. Neither claims exact values, and we found no earlier claim of the exact form.

### 5. The distance eigenvalue −1 of a family of trees
Folder: [tree-distance-eigenvalue-minus-one](tree-distance-eigenvalue-minus-one) · [Proof](tree-distance-eigenvalue-minus-one/proof.md)

- **Question.** Zhang and Lin, *Graphs with three distinct distance eigenvalues*, [arXiv:2112.10375](https://arxiv.org/abs/2112.10375) (2021), end of Section 4. The family T(4n+2) consists of the trees built from a single edge by repeatedly attaching a 4-vertex path by one of its ends. They ask whether −1 always has multiplicity one as an eigenvalue of the distance matrix.
- **Result.** Yes, for every tree in the family.
- **Lean.** The full result is checked, for the actual trees and their distance matrices.
- **Earlier claims.** None found. The journal version of the paper was not read, so we have not confirmed that it leaves the question open.

### 6. The Nath–Paul conjecture
Folder: [nath-paul-distance-laplacian](nath-paul-distance-laplacian) · [Proof](nath-paul-distance-laplacian/proof.md)

- **Question.** Nath and Paul, *On the distance Laplacian spectra of graphs*, Linear Algebra Appl. 460 (2014) 97–110, in the precise form given by Bapat, [arXiv:1411.0210](https://arxiv.org/abs/1411.0210) (2014). They conjecture that for a tree, an eigenvector for the largest distance Laplacian eigenvalue has the same monotone structure as a Fiedler vector. Bapat proved it for paths.
- **Result.** True for every tree on at least 3 vertices, and for every eigenvector of that eigenvalue.
- **Lean.** The full conjecture is checked. Numerical checks on all trees with up to 15 vertices agree.
- **Earlier claims.** None found for the full statement. Gupta, Lather and Balaji (Arch. Math. 126 (2026) 483–491) proved a weaker connectivity property. [vmoney12/math-conjecture-hunts](https://github.com/vmoney12/math-conjecture-hunts/tree/main/spectral/bapat-tree-eigenvectors) (27 November 2026) had checked the conjecture by computer for trees of up to 20 vertices, without a proof.

### 7. Bapat's monotonicity conjectures
Folder: [bapat-monotone-laplacian-conjectures](bapat-monotone-laplacian-conjectures) · [Write-up](bapat-monotone-laplacian-conjectures/writeup.md)

- **Question.** Bapat, *Monotonicity properties of certain Laplacian eigenvectors associated with trees*, [arXiv:1411.0210](https://arxiv.org/abs/1411.0210) (2014), Conjectures 1 and 2. They extend the same monotone structure to more general matrices attached to a tree.
- **Result.** Both are false in general, already for the star on 4 vertices. This does not conflict with result 6, which is the special case of the distance matrix.
- **Lean.** Both 4-vertex counterexamples are fully checked. A second, 11-vertex counterexample is checked by an exact-arithmetic script, not in Lean.
- **Earlier claims. Claimed earlier.** [vmoney12/math-conjecture-hunts](https://github.com/vmoney12/math-conjecture-hunts/tree/main/spectral/bapat-tree-eigenvectors) (27 November 2026) states that both conjectures are false, also with a counterexample on the 4-vertex star, and with another on 7 vertices whose weights depend only on distance. It has exact computer algebra checks and no Lean. We read its README and did not run its scripts. The counterexamples here were found separately, and the 4-vertex one is checked in Lean.

### 8. Adding an arc to a digraph
Folder: [distance-laplacian-digraph-arc-addition](distance-laplacian-digraph-arc-addition) · [Write-up](distance-laplacian-digraph-arc-addition/writeup.md)

- **Question.** Hogben and Reinhart, *Spectra of variants of distance matrices of graphs and digraphs: a survey*, [arXiv:2103.00647](https://arxiv.org/abs/2103.00647) (2021), Question 8.12. Adding an edge to a graph never increases the spectral radius of its distance Laplacian. They ask whether the same holds for adding an arc to a digraph.
- **Result.** No. This is a modest result: a single 4-vertex digraph where adding one arc raises the spectral radius from 8 to 7 + √3 ≈ 8.73.
- **Conflict with the survey.** The survey says the answer is yes for digraphs with at most five vertices, citing earlier computer checks. Our exhaustive computation disagrees: 504 of the 7,440 possible arc additions on 4 labelled vertices increase the spectral radius. We do not know the reason for the difference.
- **Lean.** The full counterexample is checked, including that the matrices record the true shortest-path distances. The counts over all small digraphs are computations outside Lean.
- **Earlier claims.** None found. The published journal version was not read, so the question may have been reworded or corrected there.

### 9. Trees with few distinct level eigenvalues
Folder: [level-matrix-distinct-eigenvalues](level-matrix-distinct-eigenvalues) · [Write-up](level-matrix-distinct-eigenvalues/writeup.md)

- **Question.** Dossou-Olory, *The level matrix of a tree and its spectrum*, [arXiv:2309.11194](https://arxiv.org/abs/2309.11194) (2023), Question 1. The level matrix of a rooted tree records the differences between the levels of its vertices. The paper asks for conditions on the number of distinct nonzero eigenvalues, and whether the rooted trees with exactly k distinct eigenvalues can be characterised for k > 3.
- **Result.** A partial answer: complete lists of the rooted trees with exactly 3 and exactly 4 distinct level eigenvalues. Every nonzero level eigenvalue is also shown to have multiplicity at most 2. The question for general k stays open.
- **How it is proved.** By hand, with some of the algebra (Gröbner bases) done by computer.
- **Lean.** Both classifications and the bound on multiplicities are fully checked, for actual trees.
- **Earlier claims.** The paper also says that the rooted star is the only tree with exactly two distinct nonzero level eigenvalues, which is false. That was **already pointed out** in [google-deepmind/formal-papers-2023](https://github.com/google-deepmind/formal-papers-2023). No earlier classification was found.

### 10. Two binary tree patterns
Folder: [binary-tree-patterns-wilf-equivalence](binary-tree-patterns-wilf-equivalence) · [Write-up](binary-tree-patterns-wilf-equivalence/writeup.md)

- **Question.** Gregor, Mütze and Namrata, *Combinatorial generation via permutation languages. VI. Binary trees*, [arXiv:2306.08420](https://arxiv.org/abs/2306.08420) (2023), Table 3 and Sections 8 and 9. They ask for a bijection between the binary trees avoiding the pattern (31245, 0-1-) and those avoiding (31245, 1-0-). They had checked by computer, for up to 12 nodes, that the two counts match.
- **Result.** For every n, equally many binary trees with n nodes avoid each pattern. Both counts are given by the sequence [OEIS A176677](https://oeis.org/A176677), shifted by one. The proof is by counting, so it does not give the explicit bijection the authors would like.
- **Lean.** The equality of the counts and the recursion they satisfy are fully checked, from the definition of pattern containment. Lean uses the non-contiguous reading of the "-" entries. The paper says that either reading gives the same trees.
- **Earlier claims. Claimed earlier.** DannyExperiments, "A subtree bijection for two mixed binary tree patterns" ([Zenodo 24719327](https://zenodo.org/records/24719327), 1 December 2026), gives an explicit bijection between the two families, which is what the authors asked for and proves more than the equal counts shown here. We read the abstract, not the paper. We rebuilt the map from the abstract's description and it works: a short argument by hand shows that it is a bijection for every size, and a computer check agrees up to 11 vertices. The proof here is a separate counting argument, checked in Lean from the definition of pattern containment.

### 11. Permutations with few inversions
Folder: [few-inversions-conjecture-15](few-inversions-conjecture-15) · [Write-up](few-inversions-conjecture-15/writeup.md)

- **Question.** Claesson, Franklín and Steingrímsson, *Permutations with few inversions*, Electron. J. Combin. 30(4) (2023), P4.7, Conjecture 15. The conjecture is not in the arXiv version. Let I_n(k) be the number of permutations of n elements with k inversions. For each i ≥ 1, the conjecture relates the generating function of the numbers I_n(n+i) to that of the numbers I_n(n), up to a correction given by a polynomial of degree 3i − 2. The authors checked it for i ≤ 50.
- **Result.** The conjecture is true for every i ≥ 1, with an explicit formula for the polynomial.
- **How it is proved.** By hand, using Euler's product and the Lagrange inversion formula. A script compares the formula with exact counts for i ≤ 15.
- **Lean.** The full conjecture is checked, by a different route that does not use Lagrange inversion. The explicit formula for the polynomial is proved by hand only.
- **Earlier claims. Claimed earlier, twice.** V. Jandhyala, "The superdiagonals of the Mahonian triangle" ([Zenodo 24536366](https://doi.org/10.5281/zenodo.24536366), 25 November 2026), states a proof of the full conjecture with an explicit formula for the polynomial, partly checked in Lean at first. Version 2 (17 December 2026) says that it is fully checked in Lean ([README](https://github.com/jvvk/mathematics)). DannyExperiments, "Exact generating functions for Mahonian superdiagonals" ([Zenodo 24721904](https://doi.org/10.5281/zenodo.24721904), 1 December 2026), states another. We read the abstracts, not the proofs. The proof here was found separately, and the full conjecture is checked in Lean.

### 12. Bijections of p-element subsets
Folder: [p-subset-bijections-fixed-intersection](p-subset-bijections-fixed-intersection) · [Write-up](p-subset-bijections-fixed-intersection/writeup.md)

- **Question.** Gruslys, *Degrees in oriented hypergraphs and sparse Ramsey theory*, [arXiv:1311.7082](https://arxiv.org/abs/1311.7082) (2013), Question 24, repeated in his Cambridge thesis (2018). Take all p-element subsets of an r-element set and permute them. For which r and p must some two distinct subsets keep the same intersection size? Gruslys proved that this holds when r is at least a large constant times p².
- **Result.** A partial answer. It holds whenever r ≥ 3p − 1 (and, by taking complements, whenever r ≤ (3p + 1)/2), and for every r when p or r − p is at most 8. The range between these bounds is still open when both p and r − p are at least 9.
- **How it is proved.** The bound r ≥ 3p − 1 is proved by hand. The remaining cases with p ≤ 8 are computer-assisted: a script finds a certificate for each one and verifies it in exact arithmetic.
- **Lean.** Everything claimed here is checked, including the certificates.
- **Earlier claims.** None found.

### 13. Sandpile group of a cycle of cliques
Folder: [sandpile-cycle-of-cliques](sandpile-cycle-of-cliques) · [Write-up](sandpile-cycle-of-cliques/writeup.md)

- **Question.** Tamimi, *The Sandpile & Smith Groups of Certain Classes of Graphs*, PhD thesis, University of Essex (2022), Conjecture 4.4.2. Glue a separate copy of the complete graph K_n onto each edge of a cycle of length r. The conjecture gives an exact formula for the sandpile group of the resulting graph.
- **Result.** The conjecture is true for all r, n ≥ 3: the group is (ℤ/n)^(r(n−2)−2) ⊕ ℤ/(2rn).
- **How it is proved.** By hand. Direct computation agrees with the formula for all r and n from 3 to 9.
- **Source not read.** The thesis could not be opened, so the wording of the conjecture comes from a catalogue of open problems, and any partial results in the thesis were not checked.
- **Lean.** The full theorem is checked, for all r, n ≥ 3.
- **Earlier claims. Claimed earlier, twice.** DannyExperiments, "Critical groups of necklaces of complete graphs" ([Zenodo 24719281](https://doi.org/10.5281/zenodo.24719281), 1 December 2026), and Z. He, "Critical groups of complete-graph tiles on a cyclic spine" ([Zenodo 25040136](https://zenodo.org/records/25040136), 10 December 2026), both state the same formula for all r, n ≥ 3. The second also covers more general graphs. Zenodo deleted it as spam on 18 December. We read the statements in the second [paper](https://github.com/eli3360593302-hue/published-preprints/blob/main/papers/n1207e-p-33490/v1.0/Critical%20groups%20of%20complete-graph%20tiles%20on%20a%20cyclic%20spine.pdf) and the abstract of the first, not the proofs. The proof here was found separately and is checked in Lean.

### 14. Distance-critical graphs
Folder: [distance-critical-nonhamiltonian-complement](distance-critical-nonhamiltonian-complement) · [Write-up](distance-critical-nonhamiltonian-complement/writeup.md)

- **Question.** Tauscheck, *Generalizations of the Graham–Pollak Tree Theorem*, PhD thesis, University of South Carolina (2024), Question 6.5. A connected graph is distance-critical if deleting any vertex changes the distance between some two of the remaining vertices. What is the smallest distance-critical graph whose complement has no Hamiltonian cycle? The thesis shows that the answer is between 12 and 27 vertices.
- **Result.** A partial answer: an explicit example with 17 vertices, so the smallest one has between 12 and 17. The exact minimum is still open.
- **How it is proved.** By hand, and a script confirms both properties of the graph. A separate computer search found no example on 13 or 14 vertices of one particular kind (diameter 2, with a clique on more than half the vertices). That does not rule out other small examples.
- **Lean.** The 17-vertex example is checked. The lower bound of 12 comes from the thesis, and the search for smaller examples is a computation.
- **Earlier claims.** None found.

### 15. Scheduling with k rejections
Folder: [k-rejection-scheduling-np-hardness](k-rejection-scheduling-np-hardness) · [Write-up](k-rejection-scheduling-np-hardness/writeup.md)

- **Question.** Yang, *Solutions to sequencing and bargaining games*, PhD thesis, University of Twente (2021), Conjecture 3.1. Jobs run on one machine, exactly k of them must be rejected, and rejecting a job costs an amount proportional to its weight. The conjecture says that finding the cheapest schedule is weakly NP-hard, and says the same of a second problem, with a "0-1 learning function".
- **Result.** The k-rejection half is true: the problem is NP-hard, and it can be solved in pseudo-polynomial time. The learning-function half is still open.
- **How it is proved.** By hand, with a reduction from the Partition problem. A script confirms the reduction in exact arithmetic on 40 small instances.
- **Lean.** Not complete. The reduction is checked, together with the size of its numbers and the correctness of the pseudo-polynomial algorithm. The last step, from there to the words "weakly NP-hard", is by hand: it uses the known fact that Partition is NP-hard, and Mathlib has no theory of NP-hardness.
- **Earlier claims.** None found.

### 16. Worst-case divergence from exponential families
Folder: [rauh-exponential-family-divergence](rauh-exponential-family-divergence) · [Write-up](rauh-exponential-family-divergence/writeup.md)

- **Question.** Rauh, *Optimally approximating exponential families*, Kybernetika 49(2) (2013), Conjecture 5.4 (Conjecture 29 in [arXiv:1111.0483](https://arxiv.org/abs/1111.0483)). How well can a k-dimensional exponential family approximate every probability distribution on N states? The conjecture gives the smallest possible worst-case divergence as log⌈N/(k+1)⌉, and also describes certain families that attain it.
- **Result.** The numerical part is true: the value is log⌈N/(k+1)⌉ for all 0 ≤ k < N. The second part, on which families attain it, is not treated here; see the earlier claim below.
- **How it is proved.** By hand, using Tverberg's theorem. A numerical check on 300 random families agrees.
- **Lean.** The full numerical part is checked, including Tverberg's theorem.
- **Earlier claims. Claimed earlier.** Z. He, "Minimax KL approximation and Rauh's Conjecture 5.4" ([Zenodo 24777358](https://zenodo.org/records/24777358), 3 December 2026), states the same formula for all 0 ≤ k < N. It also claims a counterexample to the second part of the conjecture, on which families attain the value. Zenodo deleted the record as spam on 18 December. We read the main theorem in the [paper](https://github.com/eli3360593302-hue/published-preprints/blob/main/papers/s6-r5-original-1758/v1.0/Minimax%20KL%20approximation%20and%20Rauh%E2%80%99s%20Conjecture%205.4.pdf) and the start of its proof, which also uses Tverberg's theorem, but did not check the proof. Its Proposition 2 gives the counterexample explicitly: a two-dimensional family on seven outcomes. A numerical check on a grid agrees with it. The proof here was found separately, and the formula is checked in Lean.

### 17. A beta-function inequality
Folder: [ppr-beta-inequality](ppr-beta-inequality) · [Write-up](ppr-beta-inequality/writeup.md)

- **Question.** Jain et al., *PAC Mode Estimation using PPR Martingale Confidence Sequences*, AISTATS 2022, [arXiv:2109.05047](https://arxiv.org/abs/2109.05047), Appendix C.2. The authors compare two stopping rules for finding the most common outcome of a random source. Their claim that one never stops later than the other rests on an inequality between beta functions, which they checked by computer for values up to 200 and conjectured in general.
- **Result.** The inequality is true in general, and strict. Together with the authors' own reduction, which was read but not rechecked in detail, this completes their comparison.
- **How it is proved.** By hand. A high-precision numerical check of 63,180 cases agrees.
- **Lean.** The full inequality is checked. The authors' reduction from their stopping rules to this inequality is not.
- **Earlier claims. Claimed earlier.** DannyExperiments, "A sharp beta-density inequality for PAC mode estimation" ([Zenodo 24572898](https://doi.org/10.5281/zenodo.24572898), 27 November 2026), states a proof with a better constant than the conjecture asks for, and the same consequence for the stopping rules. We read the abstract, not the proof. The proof here was found separately, and the inequality is checked in Lean.

### 18. Representation number of king graphs
Folder: [king-graph-representation-number](king-graph-representation-number) · [Write-up](king-graph-representation-number/writeup.md)

- **Question.** Kitaev and Pyatkin, *On the representation number of chessboard graphs*, Acta Informatica (2026), [arXiv:2609.22311](https://arxiv.org/abs/2609.22311). In the king graph, the squares of an m × n board are joined when a chess king can move between them. The representation number is the smallest k for which the graph can be encoded by a word using every vertex exactly k times, with two vertices alternating exactly when they are joined. The authors proved that it is 3 for boards with 3 or 4 rows, and left larger boards open.
- **Result.** A partial answer: it is 3 for every board whose shorter side is between 3 and 16, whatever the longer side. Boards with both sides at least 17 are still open.
- **How it is proved.** Computer-assisted. A hand proof shows that one finite certificate for a given number of rows is enough for every length. The case of 15 rows follows from 16 by removing a row. The certificates were found with a SAT solver, are included here, and are checked by a separate script. The lower bound is the authors'.
- **Lean.** The full theorem for shorter sides 3 to 16 is checked, including the certificates.
- **Earlier claims.** None found.

### 19. Representation number of toroidal grids
Folder: [toroidal-grid-representation-number](toroidal-grid-representation-number) · [Write-up](toroidal-grid-representation-number/writeup.md)

- **Question.** Alshammari, Kitaev and Pyatkin, [arXiv:2507.16469](https://arxiv.org/abs/2507.16469) (2025), Conjecture 1. A toroidal grid is an m × n grid whose opposite edges are joined up. The conjecture says that its representation number (defined under result 18) is at least 4 whenever m, n ≥ 3 and m + n ≥ 8.
- **Result.** The conjecture is false. The representation number is 3 for every grid with 3 rows, and for every grid with 4 rows and at least 6 columns. The smallest counterexample is 3 × 5. The general case with both sides at least 5 is open, although the conjecture also fails for 5 × 6, 5 × 7 and 6 × 6.
- **How it is proved.** Explicit words that repeat a fixed block, with a hand proof that checking finitely many lengths is enough, and a computer check of those lengths. The lower bound of 3 was already known.
- **Lean.** Both infinite families and the failure of the conjecture are fully checked. That the 4 × 4, 4 × 5 and 5 × 5 grids need at least 4 rests on a SAT solver, not on Lean.
- **Earlier claims.** None found.

### 20. Counting king permutations
Folder: [king-permutations-321-baxter](king-permutations-321-baxter) · [Write-up](king-permutations-321-baxter/writeup.md)

- **Question.** Li and Kitaev, *King permutations and partially ordered patterns*, Integers (2026), paper A59. A king permutation has no two neighbouring entries that are consecutive numbers. The authors ask for the number of king permutations that avoid the pattern 321 (equivalently 123), and for the number that are Baxter permutations.
- **Result.** An explicit generating function for each of the two counts.
- **How it is proved.** By hand, with inclusion and exclusion over runs of consecutive entries. Direct counts agree up to length 24 for the first question and length 12 for the second.
- **Lean.** Both theorems are fully checked, for the actual counts of permutations.
- **Earlier claims. Claimed earlier.** Z. He, "Marked bonds and exact enumeration of four classes of king permutations" ([Zenodo 24700481](https://zenodo.org/records/24700481), 1 December 2026), states answers to both problems solved here and to two more from the same paper. Zenodo deleted the record as spam on 18 December. We read the statements in the [paper](https://github.com/eli3360593302-hue/published-preprints/blob/main/papers/c3-7504/v1.0/Marked%20bonds%20and%20exact%20enumeration%20of%20four%20classes%20of%20king%20permutations.pdf), not its proofs. Its Theorems 1 and 2 cover both problems. M. Turan, "On 321-avoiding king permutations" ([Zenodo 25497214](https://doi.org/10.5281/zenodo.25497214), 21 December 2026), also states a formula for the 321-avoiding case. We read its abstract only. [sparklesviii23/solved-conjectures](https://github.com/sparklesviii23/solved-conjectures/tree/main/results/combinatorics/li-kitaev-2026-problem-1) (14 December 2026) also states a generating function for the 321-avoiding case. We read its summary only. The proofs here were found separately and are checked in Lean.

### 21. Billiard orbits in fat hooks
Folder: [fat-hook-billiard-orbits](fat-hook-billiard-orbits) · [Write-up](fat-hook-billiard-orbits/writeup.md)

- **Question.** Hemmer, *Billiard orbits in Young diagrams*, [arXiv:2609.16533](https://arxiv.org/abs/2609.16533) (2026), Problem 7.3. A ball travels diagonally inside a "fat hook", an L-shaped region made of m rows of length a above n rows of length b. Is there an explicit formula for the number of closed paths?
- **Result.** A partial answer. The number of paths equals the number of cycles of a simple explicit permutation of m + n points, so it can be computed in about m + n steps however long the rows are. This gives closed formulas in four families of cases. We have no closed formula for the remaining cases; see the earlier claims below.
- **How it is proved.** By hand, by cutting the region along a line and unfolding the paths. A script confirms the results on 27,840 fat hooks, using Hemmer's own formula for comparison.
- **Lean.** The reduction to a permutation and the four closed formulas are fully checked.
- **Earlier claims. Partly claimed earlier.** Two records answer the same problem with other formulas, based on the rank of a matrix over the field with two elements: DannyExperiments, "A Fibonacci-polynomial formula for fat-hook billiards" ([Zenodo 24666139](https://doi.org/10.5281/zenodo.24666139), 30 November 2026), and Z. He, "Boundary formulas and hole surgery for diagonal grid billiards" ([Zenodo 24806674](https://zenodo.org/records/24806674), 4 December 2026, deleted by Zenodo as spam on 18 December). Both include greatest-common-divisor formulas for special cases, which may overlap with the four families here. We read the formula for fat hooks in the second [paper](https://github.com/eli3360593302-hue/published-preprints/blob/main/papers/s6-b2-rp-27923/v1.0/Boundary%20formulas%20and%20hole%20surgery%20for%20diagonal%20grid%20billiards.pdf) and the abstract of the first, and did not check the proofs. We found no earlier claim of the permutation used here.

### 22. Representation number of bishop graphs
Folder: [bishop-graph-representation-number](bishop-graph-representation-number) · [Write-up](bishop-graph-representation-number/writeup.md)

- **Question.** Kitaev and Pyatkin, [arXiv:2609.22311](https://arxiv.org/abs/2609.22311) (2026), the same paper as result 18. In the bishop graph, two squares are joined when they lie on a common diagonal. The authors left its representation number open for boards with at least 4 rows and 4 columns.
- **Result.** A partial answer: it is 3 for every board with four rows and at least four columns. Larger boards are still open in general.
- **How it is proved.** Computer-assisted, with the method of result 18: one finite certificate, found with a SAT solver and checked by a separate script, covers every length. The lower bound is the authors'.
- **Lean.** The full theorem for four rows is checked, including the certificate.
- **Earlier claims. Claimed earlier.** [muhammadsqlan/math-with-ai](https://github.com/muhammadsqlan/math-with-ai/tree/main/results/1503) (6 December 2026) gives the same result, representation number 3 for every 4 × n board with n ≥ 4, with an explicit word. Its text is marked as a private review draft. We read the proof and found no gap, and our own computer check of its word agrees for 4 ≤ n ≤ 30. It mentions a Lean proof, which is not in the folder. The construction here was found separately and is checked in Lean. Another earlier write-up (RyGuy108/conjecture-lab, December 2026) gives general bounds, which for four rows leave the value open.

### 23. Fourier spectral method for advection
Folder: [spectral-theta-method-positivity](spectral-theta-method-positivity) · [Write-up](spectral-theta-method-positivity/writeup.md)

- **Question.** Hadjimichael, Ketcheson and Lóczi, *Positivity preservation of implicit discretizations of the advection equation*, [arXiv:2105.07403](https://arxiv.org/abs/2105.07403) (2021), Section 4.2. The advection equation, which describes something being carried along at constant speed, is solved on a periodic grid with the Fourier spectral method in space and a θ-method in time. The authors conjecture that when the number of grid points is even, the scheme can always turn nonnegative data negative.
- **Result.** The conjecture is true for every even number of grid points from 4 up, every time step and every θ from 0 to 1. The paper's companion conjecture about finite-difference schemes is the subject of [result 40](#40-finite-difference-schemes-for-advection).
- **How it is proved.** By hand. One entry of the scheme's matrix is written as an integral, and its sign follows from the location of the Gibbs maximum of a sine sum. Numerical checks on 1,160 random cases agree.
- **Lean.** The full result is checked, starting from the matrices of the method.
- **Earlier claims.** None found.

### 24. Positivity of three-stage Runge–Kutta methods
Folder: [erk33-positivity-step-size](erk33-positivity-step-size) · [Write-up](erk33-positivity-step-size/writeup.md)

- **Question.** Fekete, Ketcheson and Lóczi, *Positivity for convective semi-discretizations*, [arXiv:1610.00228](https://arxiv.org/abs/1610.00228), J. Sci. Comput. 74 (2018), Conjecture 1. Which three-stage, third-order explicit Runge–Kutta methods keep solutions nonnegative for the largest possible step size (coefficient 1)? The authors conjecture that all the methods in an explicit bow-tie-shaped region of parameters do, and proved it for one of them.
- **Result.** The conjecture is true. Together with the authors' necessary conditions, this describes exactly which methods in the generic family have coefficient 1.
- **How it is proved.** A short hand argument reduces the question to 37 explicit rational functions, whose signs a script certifies in exact arithmetic.
- **Lean.** The full result is checked, including the exact description.
- **Earlier claims.** None found. The published journal version was not read, so a later proof there is possible.

### 25. Limit of a permutation-mixture permanent
Folder: [permutation-mixture-permanent-limit](permutation-mixture-permanent-limit) · [Write-up](permutation-mixture-permanent-limit/writeup.md)

- **Question.** Liang and Han, *Sharp mean-field analysis of permutation mixtures and permutation-invariant decisions*, [arXiv:2509.12584](https://arxiv.org/abs/2509.12584) (2025), Remark 2.7. Each entry of a doubly stochastic matrix with positive entries is spread over an m × m block. The authors prove a lower bound for the limit of the suitably scaled permanent as m grows, and conjecture that it is the exact limit.
- **Result.** The conjecture is true. The same formula, with singular values in place of eigenvalues, also holds for matrices that are not symmetric.
- **How it is proved.** By hand. The permanent is rewritten as the probability that a random walk is at one point, and a local limit theorem gives its size. Numerical checks agree.
- **Lean.** The full result is checked, with the limit theorem proved rather than assumed.
- **Earlier claims.** None found.

### 26. Triangular ratio metric balls
Folder: [triangular-ratio-ball-inclusion](triangular-ratio-ball-inclusion) · [Write-up](triangular-ratio-ball-inclusion/writeup.md)

- **Question.** Rainio, *Inclusion properties of the triangular ratio metric balls*, Bull. Iranian Math. Soc. 49 (2023), [arXiv:2207.01495](https://arxiv.org/abs/2207.01495), Conjecture 5.5. Inside the unit ball, distances can be measured with the triangular ratio metric or with the hyperbolic metric. The conjecture gives the largest hyperbolic ball inside a triangular ratio ball with the same centre, and the smallest one around it.
- **Result.** The conjecture is true, in every dimension.
- **How it is proved.** By hand, with elementary inequalities and a Möbius map of the ball. Numerical checks agree.
- **Lean.** The full conjecture is checked, including that the radii cannot be improved.
- **Earlier claims. Claimed earlier.** C. Panorias, "Boundary-Distance Profiles and Sharp Extrema for Barrlund Metrics: A Proof of Rainio's Conjecture 5.5" ([Zenodo 23882705](https://doi.org/10.5281/zenodo.23882705), first posted 2 November 2026), and a second paper ([Zenodo 24270877](https://zenodo.org/records/24270877), 16 November 2026) state proofs of the complete conjecture in every dimension. We read the abstracts as they stand now, not the proofs. The proof here was found separately and is checked in Lean.

### 27. Consecutive patterns in cyclic permutations
Folder: [cyclic-consecutive-pattern-avoidability](cyclic-consecutive-pattern-avoidability) · [Write-up](cyclic-consecutive-pattern-avoidability/writeup.md)

- **Question.** Li, *Vincular pattern avoidance on cyclic permutations*, [arXiv:2107.12353](https://arxiv.org/abs/2107.12353), Enumerative Combinatorics and Applications 2:4 (2022), Conjecture 6.3 and Question 7.3. A set of patterns of length k is unavoidable if every long enough cyclic permutation contains one of them in consecutive positions. How small can such a set be? And do all the largest avoidable sets have the one form found in the paper?
- **Result.** The smallest unavoidable set has (k − 1)! patterns, as conjectured. For every k ≥ 4 there are also largest avoidable sets of another form.
- **How it is proved.** By hand. The first part takes a few lines from a result in the paper. The second uses an explicit family of permutations, which a script confirms for k from 4 to 12.
- **Lean.** Both results are fully checked.
- **Earlier claims. Partly claimed earlier.** Z. He, "Maximum cyclic avoidance beyond rotation classes" ([Zenodo 24668307](https://zenodo.org/records/24668307), 30 November 2026), states the same answer to Question 7.3 for every k ≥ 4. Zenodo deleted the record as spam on 18 December. We read the statement in the [paper](https://github.com/eli3360593302-hue/published-preprints/blob/main/papers/c2-1331/v1.0/Maximum%20cyclic%20avoidance%20beyond%20rotation%20classes.pdf), not its proof. It does not mention Conjecture 6.3. The proofs here were found separately and are checked in Lean. We found no earlier claim of Conjecture 6.3.

### 28. Non-extendable crucial permutations
Folder: [crucial-permutations-non-extendable](crucial-permutations-non-extendable) · [Write-up](crucial-permutations-non-extendable/writeup.md)

- **Question.** Avgustinovich, Kitaev and Taranenko, *On five types of crucial permutations with respect to monotone patterns*, Electron. J. Combin. 30(1) (2023), P1.40, [arXiv:2206.12499](https://arxiv.org/abs/2206.12499), Problem 6. A crucial permutation avoids an increasing pattern of length k and a decreasing pattern of length ℓ, but stops avoiding them when extended at certain sides. It is non-extendable if no insertion anywhere gives another one of the same type. Are there any besides those of the maximal length (k−1)(ℓ−1)?
- **Result.** No, for each of the five types. This is a modest result, since most of the work is in an earlier theorem.
- **How it is proved.** By hand. A short lemma reduces the question to a theorem of Damásdi, Keszegh, Malec, Tompkins, Wang and Zamora (European J. Combin. 95 (2021)). Computer enumeration of small cases agrees.
- **Lean.** The full result is checked, including the theorem it relies on.
- **Earlier claims.** None found.

### 29. Equal splits in cross-fit likelihood ratio tests
Folder: [crossfit-lrt-split-counterexample](crossfit-lrt-split-counterexample) · [Write-up](crossfit-lrt-split-counterexample/writeup.md)

- **Question.** Dunn, Ramdas, Balakrishnan and Wasserman, *Gaussian universal likelihood ratio testing*, Biometrika 110(2) (2023), [arXiv:2104.14676](https://arxiv.org/abs/2104.14676), Section 3.1. The cross-fit method splits normally distributed data into two parts to build a confidence set for the mean. The authors conjecture that splitting the data in half gives the smallest expected squared diameter.
- **Result.** A partial answer. The conjecture is false in every dimension and for every even sample size of at least 4, once the error level α is small enough: any fixed unequal split then does better. For moderate α, including the value 0.1 used in the paper's simulations, the question is still open.
- **How it is proved.** By hand, by comparing the confidence sets with intersections of balls. Numerical computations suggest that unequal splits already win at α = 0.01 in dimensions 1 and 2.
- **Lean.** The failure for small α is fully checked, starting from the statistical model. The sharper explicit condition in dimension 1 is by hand, and the numerical values are computations.
- **Earlier claims. Claimed earlier.** DannyExperiments, "Unequal splits can shrink cross-fit Gaussian confidence sets" ([Zenodo 24571971](https://doi.org/10.5281/zenodo.24571971), 26 November 2026), states a counterexample to the conjecture with four observations, and a comparison of unequal splits for a fixed sample size as α tends to 0. We read the abstract, not the proof. The proof here was found separately, and the failure for small α is checked in Lean. Both leave moderate α open. We did not read the published version of the original paper.

### 30. Symmetries of the Gauss–Kuzmin measure
Folder: [gauss-kuzmin-symmetry-density](gauss-kuzmin-symmetry-density) · [Write-up](gauss-kuzmin-symmetry-density/writeup.md)

- **Question.** Singh, Zhang and Hildebrand, *An Elementary Characterization of the Gauss–Kuzmin Measure in the Theory of Continued Fractions*, Integers 25 (2025), [arXiv:2511.01992](https://arxiv.org/abs/2511.01992), Conjectures 4 to 6. The Gauss–Kuzmin measure gives the frequency of each string of continued fraction digits. Reversing a string never changes its frequency. The authors conjecture that strings where some other rearrangement keeps the frequency become vanishingly rare.
- **Result.** A partial answer. Conjectures 4, 5(i) and 6 are true, with a proportion of order at most 1/N among strings with digits up to N. Conjecture 5(ii), on the exact growth rate for four digits, is still open.
- **How it is proved.** By hand. Each rearrangement gives a nonzero polynomial equation, and such an equation has few solutions. A script reproduces the paper's counts.
- **Lean.** All three conjectures are fully checked, with a slightly weaker constant.
- **Earlier claims. Claimed earlier.** [mohammedalmuqaimi/Gauss-Kuzmin-formal-proof](https://github.com/mohammedalmuqaimi/Gauss-Kuzmin-formal-proof) (23 December 2026) states proofs of the same three conjectures, 4, 5(i) and 6, with an explicit bound of the same order, (n! − 2)(2n − 1)N^(n−1) exceptional strings for each fixed n ≥ 4. It includes a Lean file that starts from the paper's explicit formula. Like this one, it leaves Conjecture 5(ii) open. We read its README and the statements in its Lean file, not the proof, and did not compile it. The proof here was found separately and is checked in Lean.

### 31. Replacer invaders on regular graphs
Folder: [replacer-fixation-baseline-counterexample](replacer-fixation-baseline-counterexample) · [Write-up](replacer-fixation-baseline-counterexample/writeup.md)

- **Question.** Pecho, Svoboda, Kopfová, Tkadlec and Chatterjee, *Replacers and their evolutionary stability in the Moran process on graphs*, [arXiv:2608.06552](https://arxiv.org/abs/2608.06552) (2026), Discussion. In this model of evolution, invaders of fitness r always replace a neighbour of the other type. The authors prove that their chance of taking over is below a standard baseline when r = 1 and when r ≥ 2, and ask whether this holds for every r.
- **Result.** A partial answer: no, not for small r. On the triangular prism, a graph with 6 vertices, the invaders beat the baseline for every r up to 1/150. The range 1 < r < 2 is still open.
- **How it is proved.** By an exact computation on the prism, with a hand argument for the limit of small r. The paper already notes a related failure on a graph that is not regular.
- **Lean.** The prism counterexample is fully checked, with the exact range of r, starting from the random process itself and with nothing assumed. The remarks on other graphs are computations.
- **Earlier claims.** None found.

### 32. Irreducible bicrucial permutations
Folder: [irreducible-bicrucial-lengths](irreducible-bicrucial-lengths) · [Write-up](irreducible-bicrucial-lengths/writeup.md)

- **Question.** Avgustinovich, Kitaev and Taranenko, [arXiv:2206.12499](https://arxiv.org/abs/2206.12499) (2023), the same paper as result 28, Problem 2. A bicrucial permutation is irreducible if deleting any one entry never leaves a bicrucial one. For k > ℓ, do these exist only in the lengths k + 2ℓ − 5 and 2k + ℓ − 5?
- **Result.** A partial answer: no, other lengths occur. For (k, ℓ) = (5, 4), where the two lengths are 8 and 9, the permutation 6 10 4 7 8 9 1 2 3 5 of length 10 is an example. Which lengths occur in general is still open.
- **How it is proved.** By an explicit example. Most of it can be checked by hand, and irreducibility is checked by computer.
- **Lean.** The example is fully checked. The tables of counts are computations.
- **Earlier claims.** None found.

### 33. Type B noncrossing partitions
Folder: [type-b-indivisible-noncrossing](type-b-indivisible-noncrossing) · [Write-up](type-b-indivisible-noncrossing/writeup.md)

- **Question.** Mühle, Nadeau and Williams, *k-indivisible noncrossing partitions*, Séminaire Lotharingien de Combinatoire 81 (2020), B81j, [arXiv:1904.05573](https://arxiv.org/abs/1904.05573), Conjectures 8.2 and 8.3. Noncrossing partitions have a type B version, with a symmetry built in. The authors propose a k-indivisible form of it, and conjecture formulas for the number of its elements, its zeta polynomial (which counts chains of elements), and the size of a related set of factorizations.
- **Result.** Both conjectures are true for all k, n ≥ 1. The elements are also described directly, by the lengths of their cycles.
- **How it is proved.** By hand, using published theorems of Krattenthaler and Müller and of Mühle, Nadeau and Williams. A script confirms the formulas for all kn ≤ 10.
- **Lean.** Not a complete Lean proof. The counting formulas are checked for all k and n, but one published theorem (Krattenthaler and Müller, Theorem 7(i)) is taken as a stated hypothesis. The rank sizes and the Möbius number are by hand.
- **Earlier claims. Claimed earlier, by about three days.** [MathNotSlop](https://github.com/alexlegeartis/MathNotSlop/tree/main/results/combinatorics-and-graph-theory/muehle-nadeau-williams-type-b-indivisible-noncrossing) (23 December 2026) states proofs of both conjectures, 8.2 and 8.3, for all k and n. It has no Lean. We read the statements, not the proof. The proof here was found separately, and its counts are checked in Lean assuming one published theorem. Ehrenborg and Hetyei say in [arXiv:2407.08577](https://arxiv.org/abs/2407.08577) (version 3, September 2026) that they are developing the analogous results for type B. We found no paper of theirs on it yet.

### 34. Partition models are not always optimal
Folder: [partition-model-optimality-counterexample](partition-model-optimality-counterexample) · [Write-up](partition-model-optimality-counterexample/writeup.md)

- **Question.** Montúfar and Rauh, *Scaling of model approximation errors and expected entropy distances*, Kybernetika 50(2) (2014) 234–245, [arXiv:1207.3399](https://arxiv.org/abs/1207.3399), Section 4. A statistical model is judged by how far, on average, a random distribution lies from it, measured by Kullback–Leibler divergence. The authors conjecture that among exponential families of a given dimension, partition models (constant on each block of a partition) always do best under a symmetric Dirichlet prior.
- **Result.** The conjecture is false, already for distributions on three points and models of dimension 1. An explicit family beats every partition model for the uniform prior (parameter a = 1), for a = 0.05 and a = 0.01, and for all sufficiently small a. For other values of a there is only numerical evidence.
- **How it is proved.** By an explicit family. For small a the bound is worked out by hand. The cases a = 1, 0.05 and 0.01 rest on scripts that use interval arithmetic, which keeps track of rounding errors.
- **Lean.** The Lean disproof covers every prior parameter a up to 10⁻¹⁶, which is enough to refute the conjecture. The uniform prior a = 1 rests on the interval arithmetic script, not on Lean.
- **Earlier claims.** None found.

### 35. Flag descents in wreath product quotients
Folder: [flag-eulerian-wreath-quotient](flag-eulerian-wreath-quotient) · [Write-up](flag-eulerian-wreath-quotient/writeup.md)

- **Question.** Hedmark, Hettle and Olsen, *Flag descents and Eulerian polynomials for wreath product quotients*, [arXiv:1611.06259](https://arxiv.org/abs/1611.06259) (2016), Conjecture 4.1 and Question 4.2. The authors count coloured permutations by a statistic called flag descents. They conjecture that the resulting polynomials have coefficients that read the same in both directions and rise to a single peak.
- **Result.** The conjecture is true for all sizes and all numbers of colours. The polynomial is the classical Eulerian polynomial times a power of 1 + x + ⋯ + x^(α−1), where α is the number of colours. This also answers Question 4.2.
- **How it is proved.** By hand, with a short bijection. A brute-force count agrees.
- **Lean.** The factorisation, the conjecture and Question 4.2 are checked in full. Two side remarks, on log-concavity and real roots, are by hand.
- **Earlier claims.** None found.

### 36. Inverse descents and Lipschitz polytopes
Folder: [lipschitz-polytope-inverse-descents](lipschitz-polytope-inverse-descents) · [Write-up](lipschitz-polytope-inverse-descents/writeup.md)

- **Question.** Sanyal and Stump, *Lipschitz polytopes of posets and permutation statistics*, J. Combin. Theory Ser. A (2018), [arXiv:1703.10586](https://arxiv.org/abs/1703.10586), Conjecture 3.12. Every finite partially ordered set has a Lipschitz polytope, whose lattice points are counted by its h\*-polynomial. Can that polynomial be read off from the inverse descents of a certain set of permutations?
- **Result.** Yes, for every finite partially ordered set.
- **How it is proved.** By hand, with a bijection. A script confirms it for all 5,231 labelled posets with at most 6 elements.
- **Lean.** The full result is checked, including the theorem of Sanyal and Stump that it builds on.
- **Earlier claims.** None found. We could read the published journal version only as far as Example 3.6, so it may already settle the conjecture.

### 37. Short chords in chord diagrams
Folder: [short-chords-log-concave](short-chords-log-concave) · [Write-up](short-chords-log-concave/writeup.md)

- **Question.** Cameron and Killpatrick, *Statistics on linear chord diagrams*, DMTCS 21:2 (2019) #11, [arXiv:1902.09021](https://arxiv.org/abs/1902.09021), Conjecture 1. Pair up 2n points on a line and count the pairs of neighbours, called short chords. Is the number of pairings with a given number of short chords a log-concave sequence, meaning that each term squared is at least the product of its two neighbours?
- **Result.** Yes, for every n.
- **How it is proved.** By hand, from a closed formula and bounds on ratios of its terms. A script confirms it for n up to 200.
- **Lean.** The full result is checked.
- **Earlier claims.** None found.

### 38. A graph family from order polynomials
Folder: [order-polynomial-family-W-cocomparability](order-polynomial-family-W-cocomparability) · [Write-up](order-polynomial-family-W-cocomparability/writeup.md)

- **Question.** Dong, *New expressions for order polynomials and chromatic polynomials*, J. Graph Theory 94(1) (2020) 30–58, [arXiv:1909.02310](https://arxiv.org/abs/1909.02310), Problem 5.1 and Conjecture 5.1. Which graphs belong to a family W that arises from vertex orderings, and which trees belong to it?
- **Result.** W is exactly the known class of cocomparability graphs. The trees in W are exactly the caterpillars, which are the trees that become a path when their leaves are removed, as conjectured.
- **How it is proved.** By hand. This is a modest result: the ingredients are classical, and the new part is the connection between them.
- **Lean.** Both statements are checked in full.
- **Earlier claims.** None found.

### 39. Singer cycles from tridiagonal matrices
Folder: [singer-cycles-tridiagonal-matrices](singer-cycles-tridiagonal-matrices) · [Write-up](singer-cycles-tridiagonal-matrices/writeup.md)

- **Question.** Farrokhi, *Lattice paths inside a table: Rows and columns linear combinations*, [arXiv:1910.09844](https://arxiv.org/abs/1910.09844) (2019), Conjectures 4.1 and 4.2. Two families of simple n × n tridiagonal matrices are viewed over the field with q elements. When do they have the largest possible order, qⁿ − 1?
- **Result.** Partial, for n ≥ 2. Conjecture 4.1 is true: for the first family this happens only if q is 2 or 3, and then 2n + 1 must also be prime. Only one direction of Conjecture 4.2 is proved: for the second family it happens only if q = 3 and n is a power of 2. The other direction, that it does happen in all those cases, is checked only for n = 2, 4, …, 128 and is still open.
- **How it is proved.** By hand, using determinants and factorisations of the characteristic polynomials.
- **Lean.** Both proved statements are checked in full.
- **Earlier claims. Claimed earlier.** Z. He, "Singer orders of two lattice-path transfer matrices" ([Zenodo 24806670](https://zenodo.org/records/24806670), 4 December 2026), states the same two results for n ≥ 2: that Conjecture 4.1 holds, and the same direction of Conjecture 4.2. It reports checking the other direction up to n = 1024, further than here. Zenodo deleted the record as spam on 18 December. We read the [paper](https://github.com/eli3360593302-hue/published-preprints/blob/main/papers/s6-b2-rp-27703/v1.0/Singer%20orders%20of%20two%20lattice-path%20transfer%20matrices.pdf) but did not check its proofs. The proofs here were found separately and are checked in Lean.

### 40. Finite-difference schemes for advection
Folder: [centered-fd-advection-counterexample](centered-fd-advection-counterexample) · [Write-up](centered-fd-advection-counterexample/writeup.md)

- **Question.** Hadjimichael, Ketcheson and Lóczi, [arXiv:2105.07403](https://arxiv.org/abs/2105.07403) (2021), the same paper as result 23, Section 4.1, Remark 16. The authors conjecture that for any centered finite-difference scheme in space with a θ-method in time, one particular entry of the scheme's matrix is negative whenever the number of grid points is even.
- **Result.** The conjecture is false as worded. Two explicit 5-point centered schemes, on 8 and on 16 grid points, make the entry positive for some time steps. The conjecture is still open for the standard centered schemes of maximal order, where our numerical tests support it. The two examples still do not preserve positivity at those time steps, because other entries are negative.
- **How it is proved.** By explicit examples, computed in exact arithmetic.
- **Lean.** The refutation and both examples are checked, starting from the matrices of the method.
- **Earlier claims.** None found.

### 41. Wilf equivalence and cross equivalence
Folder: [wilf-vs-cross-equivalence](wilf-vs-cross-equivalence) · [Write-up](wilf-vs-cross-equivalence/writeup.md)

- **Question.** Hadjiloucas, Michos and Savvidou, *On super-strong Wilf equivalence classes of permutations*, Electron. J. Combin. 25(2) (2018) P2.54, [arXiv:1611.04014](https://arxiv.org/abs/1611.04014), Problem 1. Two permutations are Wilf equivalent if they are contained in equally many words of each length and letter sum. Cross equivalence compares the distances between letters. Does either one imply the other?
- **Result.** Cross equivalence does not imply Wilf equivalence: 214356 and 215634 are cross equivalent but not Wilf equivalent, and no shorter example exists. In the other direction, a computer check shows that Wilf equivalence implies cross equivalence for length up to 8. In general that is still open.
- **How it is proved.** By an explicit example, counted in two independent ways. The statements about all permutations of a given length are exact computations.
- **Lean.** The example is checked. The statements for all permutations up to length 8 are by script.
- **Earlier claims. Claimed earlier, by about three days.** [MathNotSlop](https://github.com/alexlegeartis/MathNotSlop/tree/main/results/combinatorics/hadjiloucas-michos-savvidou-cross-wilf) (23 December 2026) states the same negative answer, with the pair 215364 and 214536. It also states that length six is the smallest possible and that examples exist in every larger length. It does not treat the converse, and has no Lean. We read the statements, not the proof. The example here was found separately and is checked in Lean.

### 42. Smallest 3-designs of perfect matchings
Folder: [perfect-matching-3-designs-smallest](perfect-matching-3-designs-smallest) · [Write-up](perfect-matching-3-designs-smallest/writeup.md)

- **Question.** Bamberg and Klawuhn, *On the association scheme of perfect matchings and their designs*, Algebraic Combinatorics 9(3) (2026), [arXiv:2507.00813](https://arxiv.org/abs/2507.00813), Section 6, open question (3). Is there a collection of perfect matchings of a point set, neither empty nor containing all of them, in which every three disjoint pairs of points appear together equally often?
- **Result.** Such collections had already been found by others. Our addition is the smallest order: at least 12 points are needed (n = 6), and 12 are enough. We give two examples on 12 points and one on 14.
- **How it is proved.** The lower bound is by hand. The examples were found by computer and are verified by direct counting.
- **Lean.** The smallest order is checked, including the examples on 12 points. The example on 14 points is checked by script only.
- **Earlier claims.** The question itself was answered earlier in [KenWuqianghao/kenwu-lab](https://github.com/KenWuqianghao/kenwu-lab) (16 points) and [sparklesviii23/solved-conjectures](https://github.com/sparklesviii23/solved-conjectures) (large n). We found no earlier claim about the smallest order.

### 43. Sums behind Riemann's non-differentiable function
Folder: [riemann-l4-norm-log-half](riemann-l4-norm-log-half) · [Write-up](riemann-l4-norm-log-half/writeup.md)

- **Question.** Eceizabarrena and Vilaça da Rocha, *An analytical study of flatness and intermittency through Riemann's non-differentiable functions*, SIAM J. Math. Anal., [arXiv:2103.12540](https://arxiv.org/abs/2103.12540), Conjecture 4.5. Take the sum of n^(−1/2) e^(2πin²x) for n from 1 to N. How fast does its L⁴ norm, a kind of average size over x, grow with N? The authors prove that it lies between (log N)^(1/2) and (log N)^(3/4), up to constants, and conjecture that the upper value is the true order.
- **Result.** The conjecture is false. The true order is the lower value, (log N)^(1/2). The exact constant is still open, and so is the paper's other borderline case (1/4 < s < 1/2, p = 2/(1 − 2s)).
- **How it is proved.** By hand. The fourth power of the norm is a weighted count of the solutions of a² + b² = c² + d², and the solutions are counted by size. Exact computations for N up to 8,000 agree.
- **Lean.** The full result is checked, with explicit constants: the norm lies between (log N)^(1/2) and 8 (log N)^(1/2) for every N ≥ 2. The Lean proof uses a shorter argument than the write-up, which is also described there.
- **Earlier claims.** None found.

### 44. Clearing the diagonals of two matrices
Folder: [conjugate-hollowization-counterexample](conjugate-hollowization-counterexample) · [Write-up](conjugate-hollowization-counterexample/writeup.md)

- **Question.** Damm and Faßbender, *Simultaneous hollowisation, joint numerical range, and stabilization by noise*, SIAM J. Matrix Anal. Appl. (2020), [arXiv:1910.08813](https://arxiv.org/abs/1910.08813), Conjecture 22. Take two real n × n matrices A and B with trace zero. Is there always one orthogonal matrix V for which VᵀAV has a zero diagonal and VBVᵀ has a diagonal that is zero except for its last two entries?
- **Result.** No, for every n ≥ 3. A simple pair is A = diag(−(n−1), 1, …, 1) and B with a single symmetric pair of ones off the diagonal. A relaxed version, where the two nonzero entries may sit anywhere on the diagonal, is still open.
- **How it is proved.** By hand, in four short steps. A zero diagonal for VᵀAV forces every entry of the first row of V to be ±1/√n, and then the first diagonal entry of VBVᵀ is ±2/n.
- **Lean.** The full result is checked, for every n ≥ 3.
- **Earlier claims.** A 2025 preprint, [arXiv:2508.00096](https://arxiv.org/abs/2508.00096), claims a proof of the conjecture in the real case, and this example contradicts it. Its Hermitian theorem is not affected by this example. The write-up says which statements are concerned. A public [GitHub issue](https://github.com/the-omega-institute/trureturing/issues/40360) of 5 December 2026 had already proposed the same pair of matrices, as a candidate counterexample for every n ≥ 3, with the same value 2/n. The issue says that its own attempt ended without a complete mathematical result. We read the issue text but could not open its three comments. The proof here was found separately and is checked in Lean.

### 45. Commutators and discrepancy values
Folder: [commutator-discrepancy-counterexample](commutator-discrepancy-counterexample) · [Write-up](commutator-discrepancy-counterexample/writeup.md)

- **Question.** Habib Zadeh and Sra, *Introducing discrepancy values of matrices with application to bounding norms of commutators*, Linear Algebra and its Applications (2022), [arXiv:2111.11855](https://arxiv.org/abs/2111.11855), Conjecture 7.1. The commutator AB − BA measures how far two matrices are from commuting. The conjecture bounds the partial sums of its singular values by the discrepancy values of A and B, which measure how far each matrix is from a multiple of the identity.
- **Result.** The conjecture is false. An explicit pair of complex 3 × 3 matrices, whose entries have whole-number real and imaginary parts, violates it for the sum of all three singular values. It is still open for real matrices and for the shorter partial sums.
- **How it is proved.** By an explicit example, found by a computer search and certified in exact arithmetic. The paper's Theorem 4.3 gives a second formula for discrepancy values that does not always agree with the definition, so the example is certified for both.
- **Lean.** The counterexample is checked under both readings of the discrepancy values.
- **Earlier claims.** None found for the conjecture. The problem with Theorem 4.3 had already been noticed in Google DeepMind's formalization of the paper, which lists the conjecture as open.

### 46. Spherical caps and HEALPix pixels
Folder: [healpix-cap-pixel-count-counterexample](healpix-cap-pixel-count-counterexample) · [Write-up](healpix-cap-pixel-count-counterexample/writeup.md)

- **Question.** Ferizović, Hofstadler and Mastrianni, *The spherical cap discrepancy of HEALPix points*, [arXiv:2203.07552](https://arxiv.org/abs/2203.07552) (2022), Conjecture 1. HEALPix divides the sphere into 12·4^ℓ pixels of equal area and is widely used for maps of the sky. How many pixels can the edge of one spherical cap meet? The authors conjecture that the maximum is exactly 2^(3+ℓ).
- **Result.** The conjecture is false at every resolution ℓ = 0, 1, 2, …. Some great circle always meets at least 2^(3+ℓ) + 2 pixels. For ℓ = 3 to 8, computed examples do better, for instance 2,196 pixels instead of 2,048 at ℓ = 8. Whether the conjecture is at least asymptotically right is still open, though the numbers suggest that it is not.
- **How it is proved.** By following a great circle through the pixel grid and counting the pixels it must cross. The case ℓ = 0 can be checked by hand. The larger counts come from a script.
- **Lean.** The full result is checked for every ℓ. The larger computed counts are not in Lean.
- **Earlier claims.** None found. We could not read the journal version (Proc. Steklov Inst. Math., 2023), so we do not know whether the conjecture was changed there.

### 47. Determinants of Catalan-type residues
Folder: [cigler-catalan-determinants-mod-p](cigler-catalan-determinants-mod-p) · [Write-up](cigler-catalan-determinants-mod-p/writeup.md)

- **Question.** Cigler, *Some observations about determinants which are connected with Catalan numbers and related topics*, [arXiv:1902.10468](https://arxiv.org/abs/1902.10468) (2019), Conjectures 12, 13 and 14. Replace each entry in certain matrices of binomial coefficients by its remainder modulo 2 or 3. Are the determinants and inverses given by remainders of Catalan-type numbers?
- **Result.** Conjectures 12 and 14 are true. Conjecture 13 has two formulas. The first, (109), is false as printed: its sign is wrong for some even k, first at k = 6 and n = 4. We prove a version with the correct sign. The second, (110), is true and follows from Conjecture 12.
- **How it is proved.** With Lucas's theorem on binomial coefficients modulo a prime. The write-up's proof ends in a finite exact computation, and the Lean proof replaces that by induction on digits.
- **Lean.** All of these statements are checked in full, including the failure of (109) and its corrected form.
- **Earlier claims. Partly claimed earlier.** Z. He, "Integer residue determinants and Catalan inverse columns" ([Zenodo 25120985](https://zenodo.org/records/25120985), 12 December 2026), states a proof of Conjecture 14, the same failure of (109) at k = 6 and n = 4, and a corrected sign. It says that the corrected formula and (110) follow from earlier work of Bacher. Zenodo deleted the record as spam on 18 December. We read the statements in the [paper](https://github.com/eli3360593302-hue/published-preprints/blob/main/papers/p01-integer-residue-catalan-determinants/v1.0/Integer%20residue%20determinants%20and%20Catalan%20inverse%20columns.pdf), not its proofs. It does not mention Conjecture 12. For the mod 2 formulas it cites Theorems 1.3(i) and 10.1(ii) of Bacher, [arXiv:math/0406340](https://arxiv.org/abs/math/0406340), which we have not read. The proofs here were found separately and are checked in Lean.

### 48. Smallest eigenvalues of B-spline stiffness matrices
Folder: [iga-stiffness-smallest-eigenvalues](iga-stiffness-smallest-eigenvalues) · [Write-up](iga-stiffness-smallest-eigenvalues/writeup.md)

- **Question.** Garoni, Manni, Pelosi, Serra-Capizzano and Speleers, *On the spectrum of stiffness matrices arising from isogeometric analysis*, Numer. Math. 127 (2014) 751–799, Conjecture 1. Isogeometric analysis solves equations such as those for vibrations with smooth piecewise polynomials called B-splines, which leads to a large stiffness matrix. As the grid is refined to n elements, does n² times the j-th smallest eigenvalue of this matrix approach the exact value j²π²?
- **Result.** Yes, for every spline degree p ≥ 1 and every fixed j ≥ 1. The error is of order 1/n².
- **How it is proved.** By hand. The matrix leaves out a correction called the mass matrix, and the error this causes is bounded by the stiffness matrix itself, so it fades for the lowest eigenvalues.
- **Lean.** The whole conjecture is checked, starting from the definition of the B-splines, by a somewhat different route. The sharper two-sided bound and the 1/n² rate are by hand only.
- **Earlier claims.** None found. We could not read the books on generalized locally Toeplitz sequences by Garoni and Serra-Capizzano, so an earlier proof there cannot be ruled out.

### 49. Two Hankel determinants of Krattenthaler
Folder: [krattenthaler-hankel-conjecture-16](krattenthaler-hankel-conjecture-16) · [Write-up](krattenthaler-hankel-conjecture-16/writeup.md)

- **Question.** Krattenthaler, *A determinant identity for moments of orthogonal polynomials that implies Uvarov's formula for the orthogonal polynomials of rationally related densities*, [arXiv:2103.03969](https://arxiv.org/abs/2103.03969) (2021), Conjecture 16. Two formulas are proposed for determinants built from central binomial coefficients and a variable Y. Are they right for every size n?
- **Result.** Both formulas are false as printed. The first already fails at n = 1. The second fails at n = 2, where it misses a factor of 2. We give corrected formulas and prove them for every n.
- **How it is proved.** By hand, with orthogonal polynomials: the entries are moments of a measure related to the Chebyshev polynomials. Exact computations for n up to 24 agree.
- **Lean.** Both corrected formulas are checked for every n, and so is the failure of the printed ones.
- **Earlier claims.** None found. We could not read a journal version, which may contain corrected formulas.

### 50. Sylvester matrices with Sylvester inverses
Folder: [sylvester-inverse-sylvester](sylvester-inverse-sylvester) · [Write-up](sylvester-inverse-sylvester/writeup.md)

- **Question.** Mariot, Gadouleau, Formenti and Leporati, *Mutually orthogonal latin squares based on cellular automata*, Designs, Codes and Cryptography 88 (2020), [arXiv:1906.08249](https://arxiv.org/abs/1906.08249), Section 6. A secret-sharing scheme uses the Sylvester matrix of two polynomials, each of degree n with a nonzero constant term. Over the field with two elements, its inverse is never again a Sylvester matrix. Can it be over larger finite fields?
- **Result.** Yes, over every finite field with q ≥ 3 elements. It happens exactly when the polynomials are a + bxⁿ and c + dxⁿ with ad ≠ bc, which gives (q − 1)³(q − 2) pairs for every n.
- **How it is proved.** By hand, with a short elementary argument that works over every field. A script confirms it for small cases.
- **Lean.** The full result is checked, including the count.
- **Earlier claims.** None found.

### 51. Permutations with order coprime to m
Folder: [coprime-order-permutations-monotonicity](coprime-order-permutations-monotonicity) · [Write-up](coprime-order-permutations-monotonicity/writeup.md)

- **Question.** Bamberg, Glasby, Harper and Praeger, *Permutations with orders coprime to a given integer*, Electron. J. Combin. 27(1) (2020) P1.6, [arXiv:1807.10450](https://arxiv.org/abs/1807.10450), Question 5. Take the proportion of permutations of n points whose order has no common factor with m, rescaled so that it tends to a limit. Along n = b, m + b, 2m + b, …, does it eventually only rise or only fall, for every square-free m? The authors prove this when m is prime.
- **Result.** Yes, for every square-free m, with one starting point that works for all b. The proof does not say how large the starting point is. In numerical tests it can be large, near n = 27,900 for m = 30.
- **How it is proved.** By hand, from the behaviour of the generating function near roots of unity.
- **Lean.** The full result is checked, prime m included, by a somewhat different route. The numerical starting points are by script only.
- **Earlier claims.** None found.

### 52. A field problem behind permutation codes
Folder: [kendall-tau-permutation-code-field-problem](kendall-tau-permutation-code-field-problem) · [Write-up](kendall-tau-permutation-code-field-problem/writeup.md)

- **Question.** Wang, Zhang, Yang and Ge, *New bounds of permutation codes under Hamming metric and Kendall's τ-metric*, Des. Codes Cryptogr. 85 (2017), [arXiv:1611.07188](https://arxiv.org/abs/1611.07188), Section 4. To improve a bound on error-correcting codes, the authors look for pairs (a, b) in the field with q elements for which a certain system of two equations in i, j, k has no solution. They report such pairs for q = 11, 13, 17, 19 and 23, and conjecture that they exist for infinitely many q.
- **Result.** The conjecture is true: every power of 4 works as the problem is printed, and every power of 2 works if i, j, k must be distinct, which is what the application needs. The reported pairs for 11, 13, 17, 19 and 23 do not exist under either reading. Among odd q, only 3, 5 and 9 work for distinct i, j, k, and none works as printed.
- **How it is proved.** By hand for powers of 2, with a trace argument, and for odd q ≥ 29, with Weil's bound for character sums. The odd q up to 27 are an exhaustive computer search.
- **Lean.** The conjecture and the non-existence for 11, 13, 17, 19 and 23 are checked, with nothing assumed. The theorem for odd q ≥ 29 is by hand only, and the other small odd q are by script only.
- **Earlier claims.** None found. We did not read the published journal version.

### 61. The path has the fewest alternating labelings
Folder: [tree-euler-number-path-minimum](tree-euler-number-path-minimum) · [Write-up](tree-euler-number-path-minimum/writeup.md)

- **Question.** Ehrenborg and Farjoun, *Asymptotics of the Euler number of bipartite graphs*, Adv. in Appl. Math. 44 (2010) 155–167, [arXiv:0704.1782](https://arxiv.org/abs/0704.1782), Conjecture 5.1. Label the n vertices of a tree with 1, …, n so that every vertex is either smaller than all its neighbours or larger than all of them, with the two kinds fixed by the tree's two colour classes. The number of ways to do this is the tree's Euler number. For a path it is the classical Euler number 1, 1, 2, 5, 16, 61, …. Does the path have the smallest Euler number among all trees with n vertices?
- **Result.** Yes, for every n, and only the path attains the minimum.
- **How it is proved.** By hand. If two bare branches hang from the same vertex, joining them into one longer branch strictly lowers the count. Repeating this turns any tree into the path. A script confirms the result for all trees with up to 14 vertices.
- **Lean.** The full conjecture is checked, including the case of equality, with nothing assumed.
- **Earlier claims.** None found. We read the paper's arXiv version, not the journal version.

### 62. When greedy change-making stays optimal
Folder: [change-making-subcurrency-counterexample](change-making-subcurrency-counterexample) · [Write-up](change-making-subcurrency-counterexample/writeup.md)

- **Question.** Adamaszek and Adamaszek, *Combinatorics of the change-making problem*, European J. Combin. 31 (2010) 47–63, [arXiv:0801.0120](https://arxiv.org/abs/0801.0120), Conjecture 7.6. Paying an amount greedily means always taking the largest coin that fits. For some sets of coins this always uses the fewest coins. If it does for the coins 1, a₁, a₂, …, does it still do so when only 1, a₁, a₂ and one later coin (the fourth or beyond) are kept?
- **Result.** No. Greedy is optimal for the coins 1, 2, 6, 7, 12, 13, 18, 24. With only 1, 2, 6, 13 it pays 18 as 13 + 2 + 2 + 1, although 6 + 6 + 6 uses fewer coins. The same happens in an infinite family of examples, one for every a ≥ 6. Whether it can fail when the later coin is exactly a₄ is not settled. In the counterexamples it is a₅.
- **How it is proved.** By hand. Giving each coin a weight yields a lower bound on the number of coins, and greedy meets it exactly.
- **Lean.** The full result is checked, for the whole family, with nothing assumed.
- **Earlier claims.** None found. We read the paper's arXiv version, not the journal version.

### 63. Involutions avoiding 3412 and a layered pattern
Folder: [restricted-involutions-layered-symmetry](restricted-involutions-layered-symmetry) · [Write-up](restricted-involutions-layered-symmetry/writeup.md)

- **Question.** Egge, *Restricted 3412-avoiding involutions: continued fractions, Chebyshev polynomials and enumerations*, [arXiv:math/0307050](https://arxiv.org/abs/math/0307050) (2003), Conjecture 6.10. Count the permutations of n elements that are their own inverse and avoid two patterns: 3412 and a layered pattern, made of decreasing blocks of chosen sizes. Does the count stay the same when the block sizes are put in another order?
- **Result.** Yes, for any number of blocks of any sizes, and for every n. The write-up also gives an explicit formula for the generating function.
- **How it is proved.** By hand. The permutations are turned into forests, and each block size corresponds to a matrix. These matrices commute, so their order does not matter.
- **Lean.** The full conjecture is checked by a shorter route, with nothing assumed. The explicit formula is by hand only.
- **Earlier claims. Claimed earlier, twice.** [AIOvernight/egge-mansour-summand-symmetry](https://github.com/AIOvernight/egge-mansour-summand-symmetry) (20 October 2026) states a complete Lean proof of a more general theorem: the number of 3412-avoiding involutions of each length and number of 2-cycles that avoid a direct sum does not change when the summands are reordered, for any indecomposable summands, not only decreasing ones. Its README names this conjecture as a consequence. It also mentions a conference abstract of March 2026 by Burstein and Egge announcing a proof for ordinary permutations. [MathNotSlop](https://github.com/alexlegeartis/MathNotSlop/tree/main/results/combinatorics/egge-mansour-layered-symmetry) (22 December 2026) gives a written proof of this conjecture and of the version refined by 2-cycles, by polynomial interpolation. We read the README of the first and the written proof of the second. We did not check either proof in detail. The proof here was found separately and is checked in Lean. We did not read the journal version.

### 64. Two patterns in Schröder-type permutations
Folder: [schroder-permutations-wilf-equivalence](schroder-permutations-wilf-equivalence) · [Write-up](schroder-permutations-wilf-equivalence/writeup.md)

- **Question.** Reifegerste, *On the diagram of Schröder permutations*, Electron. J. Combin. 9(2) (2003) R8, [arXiv:math/0209227](https://arxiv.org/abs/math/0209227), Conjecture 5.2. Take the permutations of n elements that avoid every pattern of length m whose last two entries are m, m − 1. Among them, do equally many avoid 12…k as avoid 213…k?
- **Result.** Yes, for all m ≥ 3, all k and all n. One explicit bijection works for all m at once.
- **How it is proved.** By hand, with the known method of rook placements on Ferrers boards and one new lemma. Direct counts agree for m and k from 3 to 6 and n up to 11.
- **Lean.** The conjecture is checked for all m, k ≥ 3 and every n, with nothing assumed. The cases k ≤ 2 are trivial and are left out of the Lean file.
- **Earlier claims.** None found. We did not search everything that cites the paper.

### 65. Signs in a tree invariant
Folder: [tree-chromatic-connector-positivity](tree-chromatic-connector-positivity) · [Write-up](tree-chromatic-connector-positivity/writeup.md)

- **Question.** Martin, Morin and Wagner, *On distinguishing trees by their chromatic symmetric functions*, J. Combin. Theory Ser. A 115 (2008), [arXiv:math/0609339](https://arxiv.org/abs/math/0609339), Conjectures 6 and 7. The paper recovers a polynomial invariant of a tree from its chromatic symmetric function, by pairing it with a fixed symmetric function Ψ. Do the coefficients of Ψ in the complete homogeneous basis have the predicted signs, and do they become whole numbers after multiplying by a standard factor? The authors checked both for n up to 20.
- **Result.** Yes to both, for every n. The second holds in a stronger form, with a smaller factor.
- **How it is proved.** By hand, from a generating function for Ψ.
- **Lean.** Both conjectures and the stronger form are checked, with nothing assumed. Lean also proves that the coefficients are those of the paper's Ψ, using Mathlib's symmetric polynomials in N ≥ n variables.
- **Earlier claims.** None found. We did not read the journal version.

### 66. Factoring the region count of a graph
Folder: [graphical-arrangement-q-factorization-counterexample](graphical-arrangement-q-factorization-counterexample) · [Write-up](graphical-arrangement-q-factorization-counterexample/writeup.md)

- **Question.** Oh, Postnikov and Yoo, *Bruhat order, smooth Schubert varieties, and hyperplane arrangements*, J. Combin. Theory Ser. A 115 (2008), [arXiv:0709.3259](https://arxiv.org/abs/0709.3259), Conjecture 24. Count the ways to direct the edges of a graph without creating a cycle, sorted by the number of edges that point from a larger to a smaller label. The paper shows that the resulting polynomial splits into simple factors, called q-numbers, whenever the vertices can be ordered in a certain nice way. Is the converse true?
- **Result.** No. There are counterexamples with 6 vertices, including a chordal one. It also fails for inversion graphs of permutations, the paper's main setting, first for permutations of 8 elements.
- **How it is proved.** With explicit examples, found by computer. An exhaustive search shows that no graph with 5 or fewer vertices is a counterexample.
- **Lean.** Both 6-vertex counterexamples are checked in full, with nothing assumed. The exhaustive searches and the inversion graphs are by script only.
- **Earlier claims.** None found. We did not read the journal version.

### 71. Up steps in lattice paths
Folder: [dyck-up-steps-heights-mod-m](dyck-up-steps-heights-mod-m) · [Write-up](dyck-up-steps-heights-mod-m/writeup.md)

- **Question.** Eu and Fu, *Exterior pairs and up step statistics on Dyck paths*, Electron. J. Combin. 18 (2011) #P92, [arXiv:1010.5673](https://arxiv.org/abs/1010.5673), Conjecture 5.2. A Dyck path is made of up and down steps, starts and ends at height 0 and never goes below it. Count these paths by the number of up steps whose height leaves a given remainder on division by m. For two pairs of remainders, the authors conjectured a formula for the difference between the two generating functions.
- **Result.** Both parts of the conjecture are true. They are the first two cases of one formula, proved here, that covers every such pair of remainders. The printed formulas contain a variable t that is not defined in the paper. It has to be read as y, since otherwise they are false.
- **How it is proved.** By hand. Each generating function solves a quadratic equation that comes from a product of 2 × 2 matrices. The equations for the two remainders in a pair have solutions that differ by an explicit fraction.
- **Lean.** Both parts and the general formula are checked from the definition of the paths, with nothing assumed.
- **Earlier claims.** None found.

### 75. A variant of Wythoff's game
Folder: [e-wythoff-conjecture-24-counterexample](e-wythoff-conjecture-24-counterexample) · [Write-up](e-wythoff-conjecture-24-counterexample/writeup.md)

- **Question.** Ho, *Two variants of Wythoff's game preserving its P-positions*, [arXiv:1202.3186](https://arxiv.org/abs/1202.3186) (2012), Conjecture 24. In the game E-Wythoff, players remove tokens from two piles, and every position has a number, its Sprague–Grundy value, that says how to play sums of games. Is the value of the position (a, 3a + r) always 4a + r − 1, for a ≥ 4 and 2 ≤ r ≤ a + 1?
- **Result.** No. The position (35, 107) has value 56, while the formula gives 141. The formula does hold for every a from 4 to 34, so this is the smallest counterexample. The paper's other two conjectures on this game, 23 and 25, stay open.
- **How it is proved.** By computer: the values follow directly from the rules of the game, and two independent programs agree.
- **Lean.** The counterexample and its minimality are checked, from the rules of the game, with nothing assumed. The number of failures beyond a = 35 is a computer count only.
- **Earlier claims.** None found.

### 76. Interval colourings of K(1,m,n)
Folder: [interval-colouring-k1mn-span](interval-colouring-k1mn-span) · [Write-up](interval-colouring-k1mn-span/writeup.md)

- **Question.** Grzesik and Khachatrian, *Interval edge-colorings of K_{1,m,n}*, [arXiv:1308.4431](https://arxiv.org/abs/1308.4431), Discrete Appl. Math. 174 (2014), Conjecture 2. An interval colouring gives the edges of a graph colours 1, …, t so that the colours at each vertex are different and consecutive. For the complete tripartite graph with parts of size 1, m and n, is t = m + n the only possible number of colours?
- **Result.** Yes. An interval colouring with t colours exists exactly when m + 1 and n + 1 have no common factor and t = m + n.
- **How it is proved.** By hand. The authors had already left only one case, t = m + n + 1. Counting the colours modulo 2, as polynomials, shows that this case would force m + 1 and n + 1 both to be even.
- **Lean.** The full conjecture is checked with nothing assumed, including the parts that the authors had proved.
- **Earlier claims.** None found. Khachatrian's PhD thesis settles the case n = m + 1.

### 77. Nested colourings of a graph and its complement
Folder: [nested-chromatic-number-complement](nested-chromatic-number-complement) · [Write-up](nested-chromatic-number-complement/writeup.md)

- **Question.** Cook, *Nested colourings of graphs*, [arXiv:1306.0140](https://arxiv.org/abs/1306.0140), Australas. J. Combin. 62 (2015), Conjecture 3.7 (3.9 on arXiv). In a nested colouring, the vertices of each colour can be ordered so that their neighbourhoods grow. For a graph with n vertices, do the least numbers of colours for the graph and for its complement always add up to at least n?
- **Result.** Yes, for every finite graph. The bound is sharp.
- **How it is proved.** By hand, in a few lines. Each vertex that can share a colour with a "larger" one in the graph cannot do so in the complement.
- **Lean.** The full conjecture is checked with nothing assumed.
- **Earlier claims.** None found.

### 78. Counting subdivisions of K4
Folder: [k4-subdivisions-wheel-counterexample](k4-subdivisions-wheel-counterexample) · [Write-up](k4-subdivisions-wheel-counterexample/writeup.md)

- **Question.** Miltzow, Schmidt and Xia, *Counting K₄-subdivisions*, Discrete Math. 338 (2015), [arXiv:1411.4819](https://arxiv.org/abs/1411.4819), Conjecture 7. Among all 3-connected graphs with n vertices, does the wheel always contain the fewest subdivided copies of K₄?
- **Result.** No. The triangular prism, with 6 vertices, contains 6 of them, and the wheel with 6 vertices contains 10. There are counterexamples for every n from 6 to 10. Whether wheels are best for all large n is open, and our searches suggest that they may be.
- **How it is proved.** By hand for the prism. The least numbers for n up to 9 come from a computer search.
- **Lean.** The conjecture is shown to be false with nothing assumed. The table for n = 7 to 10 is not in Lean.
- **Earlier claims.** None found.

### 79. Sums of k and k + 1 distinct integers
Folder: [k-sums-ratio-counterexample](k-sums-ratio-counterexample) · [Write-up](k-sums-ratio-counterexample/writeup.md)

- **Question.** Griffiths, *(k+1)-sums versus k-sums*, INTEGERS 12 (2012), A55, [arXiv:1011.4495](https://arxiv.org/abs/1011.4495), Question 1.2. For a set A of n integers, compare the number of different sums of k + 1 distinct elements with the number of different sums of k distinct elements. Griffiths proved that the ratio is at most (n − k)/(k + 1) when n is large compared with k². Does this hold whenever n > 2k?
- **Result.** No. The set {0, 1, 6, 7, 8, 10, 17, 18} has 30 different sums of three elements and 38 of four, and 38/30 is larger than 5/4. There is also a counterexample for k = 4 with 10 elements. From which n on the bound holds is open for each k.
- **How it is proved.** By computer search. The example can be checked by hand.
- **Lean.** The negative answer is checked with nothing assumed.
- **Earlier claims.** None found.

### 99. Average size of simultaneous core bipartitions
Folder: [simultaneous-core-bipartitions-average-size](simultaneous-core-bipartitions-average-size) · [Write-up](simultaneous-core-bipartitions-average-size/writeup.md)

- **Question.** Fayers, *Simultaneous core multipartitions*, European J. Combin. 76 (2019), [arXiv:1709.00079](https://arxiv.org/abs/1709.00079), Conjectures 4.6 and 4.7. A bipartition is a pair of partitions, and an s-core bipartition is one that is determined by the residues mod s of its boxes, shifted by a different charge in each part. Fayers counts the bipartitions that are cores in two ways at once. Is their average size given by his two formulas? They extend Armstrong's conjecture on ordinary partitions, which Johnson and Wang proved.
- **Result.** Yes, for every choice of parameters that the conjectures allow. One formula covers both. Together with [result 100](#100-average-size-for-two-coprime-core-conditions), this settles Conjectures 4.6, 4.7 and 4.8 of the paper.
- **How it is proved.** By hand. Fayers' own parametrisation lists every such bipartition the same number of times, by pairs of independent random vectors. The average then follows from the variance of their partial sums.
- **Lean.** Both conjectures are checked with nothing assumed, from Fayers' own definition of cores.
- **Earlier claims.** None found. We read the arXiv version, not the published one. The case a = 0 is Armstrong's conjecture and was known.

### 100. Average size for two coprime core conditions
Folder: [simultaneous-core-bipartitions-coprime](simultaneous-core-bipartitions-coprime) · [Write-up](simultaneous-core-bipartitions-coprime/writeup.md)

- **Question.** The same paper, Conjecture 4.8. Take coprime s ≤ t and 0 ≤ a < s. Is the average size of the bipartitions that are both s-cores and t-cores, for the charges (0, a), equal to ((s − 1)(t − 1)(s + t − 2a + 1) − 2a² + 2a)/12?
- **Result.** Yes. For a = 0 this is Armstrong's conjecture again. The number of these bipartitions is Fayers' own Theorem 4.5 and is not new.
- **How it is proved.** By hand. The bipartitions correspond to ways of writing t as an ordered sum of s numbers with a of the nonzero terms marked, up to rotation. The size does not change under rotation, so the average can be taken over all such sums.
- **Lean.** The full conjecture is checked with nothing assumed, from Fayers' own definition of cores.
- **Earlier claims.** None found. We read the arXiv version, not the published one.

### 101. A divisibility conjecture for core partitions
Folder: [fayers-core-polynomial-divisibility](fayers-core-polynomial-divisibility) · [Write-up](fayers-core-polynomial-divisibility/writeup.md)

- **Question.** Keith, Nath and Sellers, *On simultaneous (s, s+t, s+2t, …)-core partitions*, [arXiv:2508.00074](https://arxiv.org/abs/2508.00074), Conjecture 1.14, due to Fayers. For s coprime to t, the number of partitions with no hook length s, s + t, s + 2t, … is a power of 2 times a polynomial f in s, divided by t!. For t ≥ 2, is f always divisible by s + t + (−1)^t?
- **Result.** Yes, for every t ≥ 2. The write-up also proves the count itself, which is Theorem 1.8 of the paper, without computer algebra.
- **How it is proved.** By hand. At the claimed root, f is an alternating sum whose terms cancel in pairs. The count uses an abacus and a rotation argument.
- **Lean.** The conjecture and the count are checked with nothing assumed, starting from hook lengths.
- **Earlier claims.** None found. We did not read Fayers' original note. The count was already proved by Keith, Nath and Sellers with computer algebra.

### 102. Independent sets in token graphs
Folder: [token-graph-complete-bipartite-independence](token-graph-complete-bipartite-independence) · [Write-up](token-graph-complete-bipartite-independence/writeup.md)

- **Question.** De Alba, Carballosa, Leaños and Rivera, *Independence and matching numbers of some token graphs*, Australas. J. Combin. 76(3) (2020), [arXiv:1606.06370](https://arxiv.org/abs/1606.06370), Conjecture 3.11 (3.12 in the arXiv version). Place k tokens on different vertices of a complete bipartite graph, and join two placements when moving one token along an edge turns one into the other. Is the largest independent set of this new graph simply the larger of its two colour classes?
- **Result.** Yes, for every k. The authors had proved it for k = 2.
- **How it is proved.** By hand. The placements are sorted by the number of tokens on one side. Double counting between neighbouring levels reduces the problem to a path with weights that rise and then fall.
- **Lean.** The full conjecture is checked with nothing assumed.
- **Earlier claims.** None found. Related 2026 work treats a different version of these graphs, in which several tokens may share a vertex.

### 103. The middle matrix in CUR decompositions
Folder: [cur-middle-matrix-equivalence](cur-middle-matrix-equivalence) · [Write-up](cur-middle-matrix-equivalence/writeup.md)

- **Question.** Hamm and Huang, *Perspectives on CUR decompositions*, Appl. Comput. Harmon. Anal. (2020), [arXiv:1907.12668](https://arxiv.org/abs/1907.12668), end of Section 5. Let C be some columns of a matrix A, let R be some rows, and let U be the block where they cross. If the two approximations CU†R and CC†AR†R are equal, must U† = C†AR†? Here † is the pseudoinverse.
- **Result.** Yes, with no condition on the rank. The argument is elementary.
- **How it is proved.** By hand, in a few lines, from the fact that U† = C†C U† RR† always holds.
- **Lean.** The full answer is checked for real and complex matrices, for any matrices that satisfy the four equations defining the pseudoinverse. That every matrix has a pseudoinverse is a standard fact and is not part of the file.
- **Earlier claims.** None found. We read the arXiv version, not the typeset one.

### 104. Uniqueness of cyclic descent maps
Folder: [cyclic-descent-uniqueness](cyclic-descent-uniqueness) · [Write-up](cyclic-descent-uniqueness/writeup.md)

- **Question.** Adin, Elizalde and Roichman, *Cyclic descents for near-hook and two-row shapes*, European J. Combin. 79 (2019), [arXiv:1801.00044](https://arxiv.org/abs/1801.00044), Problem 7.4. If the standard tableaux of a shape have only two different numbers of descents, k − 1 and k, then the shape has just one cyclic descent map. Is this condition also necessary?
- **Result.** No. The tableaux of the 2 × 3 rectangle have 1, 2 or 3 descents, and there is still exactly one cyclic descent map. A computer search suggests that the only other exceptions are 3 × 2, 2 × 4 and 4 × 2. That classification is a guess and is not proved.
- **How it is proved.** By hand, by going through the five tableaux.
- **Lean.** The counterexample is checked with nothing assumed. The other shapes were checked by computer only.
- **Earlier claims.** None found. We did not see the problem list of the journal version.

### 105. Roots of the polynomials F_r of Alabdulmohsin
Folder: [degenerate-bernoulli-nonreal-roots](degenerate-bernoulli-nonreal-roots) · [Write-up](degenerate-bernoulli-nonreal-roots/writeup.md)

- **Question.** Alabdulmohsin, *A generalization of classical formulas in numerical integration and series convergence acceleration*, [arXiv:2106.07621](https://arxiv.org/abs/2106.07621), Section 3.2. The polynomials F_r(x) are defined by z/((1 + xz)^(1/x) − 1) = Σ F_r(x) z^r/r!, and F_r(0) is the Bernoulli number B_r. Are all roots of F_r real and between −1 and 1 for r ≥ 2?
- **Result.** No. F_18 has four roots that are not real, near ±0.346 ± 0.015i. Exact computation shows that all roots are real for r from 2 to 17 and that some are not for every r from 18 to 40.
- **How it is proved.** By exact computation. In Lean, F_18 breaks an inequality of Laguerre that every polynomial with only real roots satisfies.
- **Lean.** The counterexample is checked with nothing assumed, starting from the generating function. The exact number of real roots and the other values of r were checked by computer only.
- **Earlier claims.** None found.

### 106. Products of associated Hermite polynomials
Folder: [associated-hermite-linearization-counterexample](associated-hermite-linearization-counterexample) · [Write-up](associated-hermite-linearization-counterexample/writeup.md)

- **Question.** Drake, *The combinatorics of associated Hermite polynomials*, European J. Combin. 30 (2009), [arXiv:0709.0987](https://arxiv.org/abs/0709.0987), Conjecture 2.2. For ordinary Hermite polynomials, the integral of a product counts perfect matchings between blocks of points with no edge inside a block. Does the same hold for the associated Hermite polynomials, which have an extra parameter c, when the matchings get a certain weight and the blocks are ordered by size?
- **Result.** No. For blocks of sizes 1, 3, 3, 3 and c = 2, the integral is 1872 and the matchings give 1800. The conjecture holds whenever the block sizes add up to at most 8, and the first failures are at 10.
- **How it is proved.** By exact computation.
- **Lean.** The counterexample is checked with nothing assumed. The search for the smallest failures was done by computer only.
- **Earlier claims.** None found. We read the arXiv version, not the published one.

### 107. Diagram matroids and positroids
Folder: [diagram-matroid-positroid-tutte](diagram-matroid-positroid-tutte) · [Write-up](diagram-matroid-positroid-tutte/writeup.md)

- **Question.** Pawlowski, *Catalan matroid decompositions of certain positroids*, [arXiv:1502.00158](https://arxiv.org/abs/1502.00158), Conjectures 5.4 and 5.8. Each permutation of n numbers gives two matroids on 2n elements, one from a matrix whose rows are supported on intervals and one from the diagram of the permutation. Do they always have the same Tutte polynomial? And does a certain sequence of shifts turn the bases of the first into the bases of the second?
- **Result.** Yes to both, for every permutation. In Conjecture 5.8 the two blocks of column labels have to be swapped. With the labels as printed it already fails for the permutation 21, which looks like a labelling slip in the paper. Conjecture 5.3, a formula for the number of bases, then follows from Pawlowski's own Theorem 1.1. Conjecture 5.5, on when the two matroids are isomorphic, stays open.
- **How it is proved.** By hand. Each single shift keeps the number of column sets of every size and rank, by an argument based on Hall's theorem, and these numbers determine the Tutte polynomial. After all the shifts the matroid is the one from the diagram.
- **Lean.** Conjecture 5.4, and Conjecture 5.8 with the swapped labels, are checked with nothing assumed, from the paper's definitions. Conjecture 5.3 is not part of the Lean proof, because it also uses Pawlowski's Theorem 1.1.
- **Earlier claims.** None found.

### 108. Counting permutations sortable by block swaps
Folder: [cds-sortable-permutations-count](cds-sortable-permutations-count) · [Write-up](cds-sortable-permutations-count/writeup.md)

- **Question.** Adamyk, Holmes, Mayfield, Moritz, Scheepers, Tenner and Wauck, *Sorting permutations: games, genomes, and cycles*, Discrete Math. Algorithms Appl. (2017), [arXiv:1410.2353](https://arxiv.org/abs/1410.2353), Conjecture 8.1, due to Holmes and Plummer. A context directed swap exchanges two blocks of a permutation and is a model of how certain single-celled organisms rearrange their genes. Is the number of permutations of 2k + 1 letters that can be sorted by such swaps equal to (k + 1)(2k)!?
- **Result.** Yes, for every k. For an even number n of letters, where the paper has no conjecture, the number is (n − 1)!(n² + 3n − 2)/(2(n + 2)).
- **How it is proved.** By hand. A theorem of the paper turns the question into counting long cycles whose product with a fixed cycle separates two points. That count follows from the total number of cycles in such products, which is computed with a sum over signs.
- **Lean.** Both formulas are checked with nothing assumed, from the definition of the swaps. This includes the theorem of the paper that the proof uses.
- **Earlier claims.** No earlier proof found. A machine-made program in the LODA collection, fitted to the 14 known values, gives the same numbers for odd and even n, without a formula or a proof. We have not seen Holmes and Plummer's own note.

### 109. An operator inequality conjecture of Conde, Moslehian and Seddik
Folder: [corach-porta-recht-k-conjecture](corach-porta-recht-k-conjecture) · [Write-up](corach-porta-recht-k-conjecture/writeup.md)

- **Question.** Conde, Moslehian and Seddik, *Operator inequalities related to the Corach–Porta–Recht inequality*, Linear Algebra Appl. 436 (2012), [arXiv:1109.1778](https://arxiv.org/abs/1109.1778), Conjecture 2.8. Fix k between 0 and 2, and take nonzero numbers λ₁, …, λₙ with |λᵢ/λⱼ + λⱼ/λᵢ + k| ≥ k + 2 for all i and j. Is the matrix with entries λᵢλⱼ/(λᵢ² + λⱼ² + kλᵢλⱼ) always positive semidefinite?
- **Result.** Only for k = 0. For every k with 0 < k ≤ 2 there is a counterexample with three numbers. For k = 2, the numbers 6, −36 and −1 work.
- **How it is proved.** For k = 0 the matrix is an integral of squares. For k > 0, choose the numbers so that two pairs meet the condition with equality. An explicit vector then gives a negative value.
- **Lean.** The full answer, for every k from 0 to 2, is checked with nothing assumed.
- **Further result, outside Lean.** Theorem 2.9 of the paper assumes the conjecture. By hand, the description it gives fails for every k with 0 < k ≤ 2 once the space has dimension at least 3.
- **Earlier claims.** None found. Some of the papers that cite this one could not be read in full.

### 128. The smallest saturated matrices for a three-row pattern
Folder: [dpt-saturation-conjecture-4-12](dpt-saturation-conjecture-4-12) · [Write-up](dpt-saturation-conjecture-4-12/writeup.md)

- **Question.** Dudek, Pikhurko and Thomason, *On minimum saturated matrices*, Graphs Combin. 29 (2013), [arXiv:0909.1970](https://arxiv.org/abs/0909.1970), Conjecture 4.12. Take tables of zeros and ones with n rows and no repeated column. Avoid the pattern F with three rows and the five columns 000, 110, 101, 011 and 111, up to reordering rows and columns. A table is saturated if it avoids F but adding any new column creates it. Is the smallest number of columns of a saturated table equal to 7 for every n ≥ 8?
- **Result.** Yes. The authors had shown that 7 columns are enough, and had the exact values for n = 3 to 7.
- **How it is proved.** Constant and repeated rows can be removed, so a saturated table with at most 6 columns would reduce to one of finitely many small cases. A search rules them all out.
- **Lean.** The full conjecture is checked with nothing assumed, from the paper's definitions, and also for n = 7. The search runs inside Lean and is proved correct there.
- **Earlier claims.** We found no earlier proof. The text of five of the six papers listed as citing this one was searched. The sixth, a survey of saturated graphs, was read only in part.

### 129. Saturated matrices without a triangle pattern
Folder: [dpt-saturation-conjecture-4-16](dpt-saturation-conjecture-4-16) · [Write-up](dpt-saturation-conjecture-4-16/writeup.md)

- **Question.** The same paper as result 128, Conjecture 4.16 (Conjecture 3 in the authors' copy of the journal version). Now the pattern to avoid has three rows and the three columns 110, 101 and 011, or these three together with 111. Is the smallest number of columns of a saturated table with n rows equal to 3n − 2 in both cases, for every n ≥ 7?
- **Result.** Yes, and for every n ≥ 2. The authors had shown that 3n − 2 columns are enough, had checked n = 3 to 6 by computer, and had a lower bound of the form n + c√n for the first pattern.
- **How it is proved.** By hand. Read the columns as sets. In a saturated family the intersection of two members is again a member. Each pair of rows is then turned into a vector, as for the bars of a rigid framework in the plane, and each member with at least two elements adds at most one new dimension. The whole space has dimension 2n − 3, so there are at least that many such members, besides the empty set and the n single elements.
- **Lean.** Both halves of the conjecture are checked with nothing assumed, from the paper's definitions, for every n ≥ 2.
- **Earlier claims.** We found no earlier proof. The text of five of the six papers listed as citing this one was searched. The sixth, a survey of saturated graphs, was read only in part.

### 135. A strictly convex set with a non-open projection
Folder: [strictly-convex-sets-non-open-maps](strictly-convex-sets-non-open-maps) · [Write-up](strictly-convex-sets-non-open-maps/writeup.md)

- **Question.** Akemann, Shell and Weaver, *Locally nonconical convexity*, J. Convex Anal. 8 (2001), 87–107, [arXiv:math/0005194](https://arxiv.org/abs/math/0005194), open problem at the end of Section 4. Take a closed, bounded, strictly convex set Q in a Hilbert space, which means that its boundary contains no line segments, and a bounded linear map T to n-dimensional space. Is T, restricted to Q, always an open map onto its image? Roughly: if a point of the image moves a little, can a point of Q above it follow by moving only a little?
- **Result.** No, for every n ≥ 2. There is one such set in the sequence space ℓ² for which the map to the first n coordinates is not open. There is not even a continuous way to choose a point of the set above each point of the image. For n = 1 the answer is yes, for every convex set.
- **How it is proved.** By hand, with an explicit set. It lies above a parabola in the first two coordinates. Near a sequence of points on the parabola that tends to the origin, small penalty terms force a further coordinate to be close to 1, a different coordinate each time. At the origin itself all other coordinates must be 0.
- **Lean.** The counterexample for every n ≥ 2, the failure of a continuous choice and the case n = 1 are checked with nothing assumed.
- **Earlier claims.** None found. Repovš and Semenov, [arXiv:0803.4254](https://arxiv.org/abs/0803.4254), have a counterexample with an infinite-dimensional image and a set that is not strictly convex. Shell's follow-up paper of 2003 and a 2007 paper of Grząślewicz and Seredyński could not be opened, so an earlier answer there cannot be excluded.

### 136. Line intersections that reach every rational point
Folder: [iterated-line-intersections-rational-points](iterated-line-intersections-rational-points) · [Write-up](iterated-line-intersections-rational-points/writeup.md)

- **Question.** Hillar and Rhea, *A result about the density of iterated line intersections in the plane*, Comput. Geom. 33 (2006), 106–114, [arXiv:math/0507472](https://arxiv.org/abs/math/0507472), Conjecture 1.5. Start with finitely many points in the plane, draw every line through two of them, and keep the points where these lines cross. Repeat with the new points. If the starting points have rational coordinates and the process never settles down, is every rational point of the plane reached at some step?
- **Result.** Yes. The process settles down only for a few simple starting sets, listed in the paper: the empty set, points on a line, points on a line with one extra point, a parallelogram, and a parallelogram with its centre. Every other finite set of rational points reaches all rational points.
- **How it is proved.** By hand. If no two of the lines were ever parallel, the classical construction of all rational points in the projective plane would also reach points at infinity, which is impossible. So two parallel lines appear, and with them a trapezoid. If it is not a parallelogram, projecting between its two parallel sides gives all rational points. A parallelogram with a further point leads back to that case.
- **Lean.** The full conjecture is checked with nothing assumed, for points in the real plane. The list of sets that settle down is the paper's own result and is not part of the Lean proof.
- **Earlier claims.** None found. In the projective plane, points at infinity included, the corresponding statement for four points in general position is classical. The part proved here is the one for the ordinary plane, where parallel lines give no point. Most of the papers citing the question were judged by title only.

### 137. Words in two positive definite 2×2 matrices
Folder: [positive-definite-words-sign-patterns](positive-definite-words-sign-patterns) · [Write-up](positive-definite-words-sign-patterns/writeup.md)

- **Question.** Hillar, Johnson and Spitkovsky, *Positive eigenvalues and two-letter generalized words*, Electron. J. Linear Algebra 9 (2002), 21–26, [arXiv:math/0504573](https://arxiv.org/abs/math/0504573), after Theorem 6. Take two positive definite 2×2 matrices A and B and multiply real powers of them in turn: a power of A, a power of B, a power of A, and so on. For some lists of exponents the product has only positive eigenvalues whatever A and B are. Does this depend only on the signs of the exponents? The paper shows that it does for words with two powers of each matrix.
- **Result.** No, already with three powers of each matrix. The word A B⁻¹ A B A⁻¹ B always has positive eigenvalues, for matrices of every size. The word A B⁻³ A B A⁻² B² has the same signs, but its eigenvalues are not real for A = diag(4, 3) and B = [[5, 1], [1, 5]]. Every choice of sizes for a given sign pattern is good exactly when all the exponents of A, or all those of B, have the same sign. There is also a sign condition, a nonzero winding number, under which no choice of sizes is good.
- **How it is proved.** By hand. The good word is a product of two positive definite matrices. For the bad words, follow the angle by which the word turns a vector. If the total turn exceeds half a circle for some A and B, then by continuity it equals half a circle for others, and there the word has a negative eigenvalue. For strongly stretching A and B each factor turns the vector by about an eighth of a circle, in a direction given by the signs.
- **Lean.** All three theorems are checked with nothing assumed, for complex positive definite matrices and arbitrary real powers. The numerical example was checked separately in exact arithmetic.
- **Earlier claims.** None found. The paper's Theorem 6 already covers part of the winding condition; the new part is the reduced classes divisible by 4. Garbe and Wei ([arXiv:2605.02314](https://arxiv.org/abs/2605.02314)) characterize the ordinary words that are good for matrices of every size, and Leo Gao ([GitHub](https://github.com/Leo66Gao/solved-conjectures/tree/main/16-positive-matrix-words), November 2026) claims the same for real exponents. Neither decides the 2×2 case. One work that cites the question, Hillar's doctoral thesis, was not read.

### 138. Deep holes that see their lattice differently
Folder: [lattice-deep-holes-symmetries](lattice-deep-holes-symmetries) · [Write-up](lattice-deep-holes-symmetries/writeup.md)

- **Question.** Bétermin and Petrache, *Dimension reduction techniques for the minimization of theta functions on lattices*, J. Math. Phys. 58 (2017), [arXiv:1607.08716](https://arxiv.org/abs/1607.08716), Question 2.11. The deep holes of a lattice are the points farthest from it. Take one deep hole from each class modulo the lattice. Does the difference of any two of them always see the lattice in the same way, meaning with the same list of distances to the lattice points?
- **Result.** No. This is a small result. The lattice E₈ already fails, by a short computation, while A₂ and D₄ have the property. The addition here is a counterexample in dimension 3, the body-centred cubic lattice, with a complete Lean proof.
- **How it is proved.** By hand. For the body-centred cubic lattice, take the deep holes (½, ¼, 0), (½, −¼, 0) and (0, ½, ¼). The difference of the first and third is at distance √(1/8) from a lattice point. The difference of the first and second is at distance at least ½ from all of them.
- **Lean.** The body-centred cubic counterexample is checked with nothing assumed, for every choice of representatives. The E₈ computation was done in exact arithmetic and is not part of the Lean proof.
- **Earlier claims.** None found. Most of the papers citing the question were judged by title only.

### 139. Two conjectures on entrywise products of matrices
Folder: [hadamard-index-two-conjectures](hadamard-index-two-conjectures) · [Write-up](hadamard-index-two-conjectures/writeup.md)

- **Question.** Corach and Stojanoff, *Index of Hadamard multiplication by positive matrices II*, Linear Algebra Appl. 332–334 (2001), [arXiv:math/9911152](https://arxiv.org/abs/math/9911152). Fix a positive semidefinite matrix A and multiply other positive semidefinite matrices B by it entry by entry. An index of A measures how much this can shrink B: I(A) compares the matrices themselves, and I(N, A) compares their sizes in a norm N. The authors conjecture that if I(A) equals the index for the spectral norm and is not 0, then A has no negative entries. They also conjecture that, for every unitarily invariant norm, the worst case is a rank one projection.
- **Result.** Both are false for 3×3 matrices. For the first, A with rows (11, −1, 2), (−1, 11, 2), (2, 2, 8) has both indices equal to 4. For the second, take the sum of the two largest singular values as the norm, and A with 1 on the diagonal and −½ elsewhere. Every rank one projection gives ratio 1, but B = A gives ¾. In place of the first conjecture there is an exact criterion for the two indices to be equal. The second conjecture does hold for all Schatten norms.
- **How it is proved.** By hand. The criterion adds one condition to a vector equation that the authors had already derived from equal indices. The Schatten case is a short extension of their proof for the Frobenius norm, using McCarthy's inequality.
- **Lean.** Both counterexamples, the criterion and the Schatten case are checked with nothing assumed, McCarthy's inequality included.
- **Earlier claims.** None found. Two later papers that restate the theory, one of them with Massey and Ruiz ([arXiv:0811.3159](https://arxiv.org/abs/0811.3159)), don't treat the conjectures. One paper that cites the source, by Massey and Stojanoff, was not read.

### 142. Which powers of polynomials can be dependent
Folder: [reznick-tickets-all-finite-sets](reznick-tickets-all-finite-sets) · [Write-up](reznick-tickets-all-finite-sets/writeup.md)

- **Question.** Reznick, *Patterns of dependence among powers of polynomials*, DIMACS Series 60 (2003), [arXiv:math/0106060](https://arxiv.org/abs/math/0106060), Conjecture 1. Take a family of homogeneous polynomials of the same degree, no two of them proportional, and raise all of them to the power m. For some m the powers may be linearly dependent. The set of these m is the ticket of the family, and it is always finite. For example, x, y and x + y have ticket {1}, and x² − y², 2xy and x² + y² have ticket {2}. Is every finite set of positive integers a ticket?
- **Result.** Yes, and polynomials in two variables are enough.
- **How it is proved.** By hand. For each number a, a cut-off binomial series gives a polynomial whose a-th power has almost no low-order terms. Together with suitable monomials it forms a family with ticket exactly {a}. Shifting such families by well-separated powers of one variable joins them without creating new relations.
- **Lean.** The conjecture and the two-variable form are both checked with nothing assumed.
- **Earlier claims.** None found. Three of the works that cite the paper were not read; they are listed in the write-up.

### 143. Large symbols for small Toeplitz matrices
Folder: [toeplitz-minimax-courtney-sarason](toeplitz-minimax-courtney-sarason) · [Write-up](toeplitz-minimax-courtney-sarason/writeup.md)

- **Question.** Courtney and Sarason, *A mini-max problem for self-adjoint Toeplitz matrices*, Mathematica Scandinavica 110 (2012), 82–98, [arXiv:1009.2553](https://arxiv.org/abs/1009.2553), Question 1. A self-adjoint Toeplitz matrix of size N + 1 lists the first Fourier coefficients of many bounded functions on the circle. The smallest possible maximum of such a function is at least the norm of the matrix. Let c_N be the largest ratio of the two over all nonzero matrices of that size. It is known that c_1 = π/2. Is c_N > π/2 for all N > 1? The authors conjectured yes. They showed it for N from 2 to 7 with explicit examples, and so for all multiples of these numbers.
- **Result.** Yes, for every N ≥ 2. The proof gives c_N > 1.617, while π/2 is about 1.571.
- **Still open.** Question 2 of the paper, whether c_N strictly increases with N. The write-up shows only that c_N ≥ c_M when N ≥ M², so that c_N has a limit.
- **How it is proved.** By hand. For N other than 3, an explicit matrix with only five nonzero diagonals splits into blocks of size at most 3, which gives its norm. Testing against a cosine polynomial bounds every function with these Fourier coefficients from below. N = 3 has its own example.
- **Lean.** The answer to Question 1 is checked for every N ≥ 2 with nothing assumed. The statement about N ≥ M² is by hand only.
- **Earlier claims.** None found. Two of the works that cite the paper were not read in full; they are listed in the write-up.

### 144. Local minima of the commutator norm
Folder: [exel-commutator-norm-local-minimum](exel-commutator-norm-local-minimum) · [Write-up](exel-commutator-norm-local-minimum/writeup.md)

- **Question.** Exel, *The soft torus II: a variational analysis of commutator norms*, Journal of Functional Analysis 126 (1994), 259–273, [arXiv:funct-an/9212004](https://arxiv.org/abs/funct-an/9212004), Conjecture 5.5. For two unitary matrices u and v, the norm of uv − vu measures how far they are from commuting. Voiculescu's unitaries, a diagonal matrix of n-th roots of unity and a cyclic shift, are a local minimum of this norm for n ≥ 3: no small change brings them closer to commuting. Exel gave a necessary condition for a pair built from several blocks to be a local minimum and conjectured that it is also sufficient. His test case adds an identity block of size m to Voiculescu's unitaries. He could not decide even n = 3 and m = 1.
- **Result.** The conjecture is false, already for n = 3 and m = 1. The test pair is not a local minimum for any n ≥ 3 and m ≥ 1. More generally, take an irreducible pair with uv = λvu and λ ≠ ±1, and add any commuting block. The result is never a local minimum.
- **How it is proved.** By hand. A small change of size t that mixes the two blocks, with a correction of size t² inside the first block, lowers the norm by a multiple of t². Without the correction the drop does not show, which may explain why computer experiments supported the conjecture.
- **Lean.** The counterexample for n = 3 and m = 1, which refutes the conjecture, is checked with nothing assumed. The results for all other n and m, and for general pairs, are by hand only.
- **Earlier claims.** None found. Eilers and Loring, *Computing contingencies for stable relations* (1999), and the journal version of Exel's paper were not read.

### 145. Spaces of matrices over the field with two elements
Folder: [nonreflexive-operator-spaces-minimal-rank-f2](nonreflexive-operator-spaces-minimal-rank-f2) · [Write-up](nonreflexive-operator-spaces-minimal-rank-f2/writeup.md)

- **Question.** De Seguins Pazzis, *On the minimal rank in non-reflexive operator spaces over finite fields*, Linear Algebra and its Applications 462 (2014), 126–132, [arXiv:1406.3367](https://arxiv.org/abs/1406.3367), page 4. Take an n-dimensional space S of linear maps. It is non-reflexive if some map outside S agrees, at each single vector, with some member of S. The author proved that such a space always contains a nonzero map of rank at most 2n − 2. Over finite fields with more than n elements, the bound improves to 2n − 3 for n ≥ 3. Does 2n − 3 hold for every finite field?
- **Result.** No. Over the field with two elements it fails for every n ≥ 3. For each n ≥ 2 there is a non-reflexive n-dimensional space of square matrices of size 2n − 2 in which every nonzero matrix is invertible. So 2n − 2 is the best possible bound there. Fields with more than two and at most n elements stay open, for example three elements and n = 3. A related question from the same page is [result 146](#146-locally-linearly-dependent-spaces-over-the-field-with-two-elements).
- **How it is proved.** By hand, with an explicit construction on pairs of elements of the field with 2^(n−1) elements. It uses that squaring is additive in characteristic 2. A computer search found the case n = 3 first and suggested the pattern.
- **Lean.** The full answer for the field with two elements is checked for every n, with nothing assumed.
- **Earlier claims.** None found.

### 146. Locally linearly dependent spaces over the field with two elements
Folder: [lld-hyperplanes-minimal-rank-f2](lld-hyperplanes-minimal-rank-f2) · [Write-up](lld-hyperplanes-minimal-rank-f2/writeup.md)

- **Question.** De Seguins Pazzis asked this on page 4 of the paper behind [result 145](#145-spaces-of-matrices-over-the-field-with-two-elements), [arXiv:1406.3367](https://arxiv.org/abs/1406.3367), and earlier in Section 4.4 of [arXiv:1306.1845](https://arxiv.org/abs/1306.1845). A space of linear maps is locally linearly dependent if every vector is sent to zero by some nonzero map in the space. Take such a space of dimension n + 1 and an n-dimensional subspace T of it, with n ≥ 2. Over fields with more than n elements, Meshulam and Šemrl showed that T contains a nonzero map of rank at most 2n − 2. Does this hold over every field?
- **Result.** No. Over the field with two elements it fails for every n ≥ 2. There is an example in which every nonzero map in T has rank exactly 2n − 1. Fields with more than two and at most n elements stay open.
- **How it is proved.** By hand, with an explicit construction on pairs of elements of the field with 2^n elements. It is close to the construction in result 145. A computer search found an example for n = 2 first and suggested the pattern.
- **Lean.** The full answer for the field with two elements is checked for every n ≥ 2, with nothing assumed.
- **Earlier claims.** The case n = 2 can be read off the author's own classification of small spaces, Theorem 5.1 of [arXiv:1405.1575](https://arxiv.org/abs/1405.1575), although that paper does not point it out. For n ≥ 3, none found.

### 147. Coefficients of Eisenstein polynomials in the Carlitz tower
Folder: [kunzer-wirsing-eisenstein-coefficients](kunzer-wirsing-eisenstein-coefficients) · [Write-up](kunzer-wirsing-eisenstein-coefficients/writeup.md)

- **Question.** Künzer and Wirsing, *On coefficient valuations of Eisenstein polynomials*, Journal de Théorie des Nombres de Bordeaux 17 (2005), 801–823, [arXiv:math/0307219](https://arxiv.org/abs/math/0307219), Conjecture 6.11. Over the field with q elements, q a power of an odd prime p, the Carlitz module builds a tower of fields. The minimal polynomial of each step over an earlier one has coefficients a(i, j). The authors predicted, from the base-q digits of q^i − j, exactly which coefficients vanish and the valuation of every other one.
- **Result.** The conjecture is true when q is prime and false for every higher power of p. The smallest failure is q = 9, where a(2, 43) is zero although the conjecture predicts a nonzero value. The corrected statement is proved for every q: a coefficient vanishes exactly when some binomial coefficient of consecutive digits is divisible by p, and otherwise its valuation is as conjectured. There is also an exact formula for every coefficient.
- **How it is proved.** By hand. All the minimal polynomials are iterates of one polynomial X(X − Y)^(q−1), and a closed form for these iterates gives each coefficient as a single multinomial term. Lucas's theorem then decides when it vanishes.
- **Lean.** All three statements are checked for the paper's own objects: the Carlitz tower, the field E\_m as the paper's fixed field, the minimal polynomials over E\_m and the valuation at ϖ\_m, with nothing assumed.
- **Earlier claims.** None found.

### 148. Twin and reciprocal tetrahedra
Folder: [tetrahedron-twin-reciprocal-infinite-order](tetrahedron-twin-reciprocal-infinite-order) · [Write-up](tetrahedron-twin-reciprocal-infinite-order/writeup.md)

- **Question.** T. F. Havel, *An Extension of Heron's Formula to Tetrahedra, and the Projective Nature of Its Zeros*, [arXiv:2204.08089](https://arxiv.org/abs/2204.08089) (published in four parts in The Pi Mu Epsilon Journal), defines two involutions on tetrahedra: the reciprocal (Fiedler's inverse, up to scale) and the twin (swap the natural parameters of opposite edges). Conjecture 9 in Part IV asks whether their compositions have finite order. The author calls it "most likely wistful thinking".
- **Result.** The conjecture is false. For every k ≥ 1 there is a non-degenerate tetrahedron such that k rounds of "twin, then reciprocal" never return a tetrahedron similar to it (vertex labels kept), whatever positive scale is used for the reciprocal.
- **How it is proved.** A tetrahedron is described by the Gram matrix of the three bivectors AB×CD, AC×BD, AD×BC. In these terms the twin has an explicit formula and the reciprocal is the matrix inverse. One tetrahedron is mapped to a multiple of itself every two steps, and along that orbit the derivative stretches one direction by the factor 8/5, so nearby tetrahedra drift away.
- **Lean.** The whole statement is checked for tetrahedra given by their vertices, with the natural parameters defined geometrically as in the paper (areas of contact triangles of the in-sphere), with nothing assumed. The variant that allows relabelling the vertices is argued by hand in the write-up.
- **Earlier claims.** None found.

### 149. Simplices with nonobtuse faces of a given size
Folder: [nonobtuse-k-faces-obtuse-angle-bound](nonobtuse-k-faces-obtuse-angle-bound) · [Write-up](nonobtuse-k-faces-obtuse-angle-bound/writeup.md)

- **Question.** J. H. Brandts and A. Cihangir, *Geometric aspects of the symmetric inverse M-matrix problem*, Linear Algebra Appl. 506 (2016), [arXiv:1512.02940](https://arxiv.org/abs/1512.02940), Conjecture 3.25. Let S be an n-simplex all of whose faces with k + 1 vertices are nonobtuse. Then each facet makes an obtuse dihedral angle with at most n − k other facets, so S has at most ⌊(n+1)(n−k)/2⌋ obtuse dihedral angles. In matrix form, for a vertex Gramian G, the solution of Gx = e has at most n − k negative entries, and the solution of Gy = e\_j has a bounded number of positive entries. The authors proved k = 2 and k = n − 1; k = 1 is due to Fiedler.
- **Result.** True for every n and every 1 ≤ k ≤ n, in all its parts. The conjecture as printed says that y has at most k + 1 positive entries. That is false for k = 1 (a facet of a tetrahedron can make obtuse angles with two others), and it does not match the authors' own case k = n − 1, so we read it as a misprint for n − k + 1, and prove that.
- **How it is proved.** By hand, in about half a page. If a facet made too many obtuse angles, the foot of the altitude onto it would have more than n − k negative barycentric coordinates. Projecting onto a suitable face with k vertices then gives a nonobtuse face whose altitude foot has a negative coordinate, which is impossible.
- **Lean.** Both bounds and the matrix form are checked for simplices in any real inner product space, with normals and dihedral angles defined geometrically, with nothing assumed.
- **Earlier claims.** None found. The journal version, the rest of Cihangir's 2016 thesis, the 2020 Springer book of Brandts, Korotov and Křížek, and their 2015 paper on angle sums could not be read.

### 150. Pairs on which a rearrangement adds like XOR
Folder: [walsh-rearrangement-3n-counterexample](walsh-rearrangement-3n-counterexample) · [Write-up](walsh-rearrangement-3n-counterexample/writeup.md)

- **Question.** A. Hinrichs and J. Wenzel, *On the non-equivalence of rearranged Walsh and trigonometric systems in L\_p*, Studia Math. 159 (2003), [arXiv:math/0308091](https://arxiv.org/abs/math/0308091), final remark 2. For a permutation σ of {0, 1, 2, …}, count the pairs (k, l) with k + l < 2^n and σ(k) ⊕ σ(l) = σ(k + l), where ⊕ is binary addition without carries (XOR). The identity gives exactly 3^n pairs. The authors conjectured that no permutation gives more, and checked this by computer for n ≤ 4.
- **Result.** False for every n ≥ 5. An explicit permutation of the 32 numbers below 2^5 gives 249 pairs, more than 3^5 = 243. Acting with it on the lowest five binary digits gives at least 249·3^(n−5) > 3^n pairs for every n ≥ 5. The companion conjecture in the same remark, that the identity maximises the number of triples in the sets A\_n, is not touched.
- **How it is proved.** The permutation was found by a computer search. The count 249 is a finite check, and each extra binary digit at least triples the count.
- **Lean.** The whole statement is checked, including the count 249 and the step to every n ≥ 5, with nothing assumed.
- **Earlier claims.** None found. The journal version of the remark was not read.

### 151. Degenerate tetrahedra two to two
Folder: [degenerate-tetrahedra-two-to-two](degenerate-tetrahedra-two-to-two) · [Write-up](degenerate-tetrahedra-two-to-two/writeup.md)

- **Question.** T. F. Havel, *An Extension of Heron's Formula to Tetrahedra, and the Projective Nature of Its Zeros*, [arXiv:2204.08089](https://arxiv.org/abs/2204.08089), Conjecture 6 in Appendix D of Part IV. A degenerate tetrahedron is given by six positive natural parameters u, v, w, x, y, z on which Havel's determinant Ω vanishes. Havel proposed equations (42) and (III:16) linking them to five numbers α, β, γ, δ, ς, and conjectured that they generically give a 2:2 relation with the set of those numbers where αβγδ > 0, the signs are not all equal and ς exceeds a bound √ρ₊. His evidence was numerical.
- **Result.** True. For every point of the set with α, β, γ, δ distinct there are exactly two degenerate tetrahedra, and below the bound there are none. Each degenerate tetrahedron corresponds to exactly two points, p and −p, and both lie in the set in the generic case. Havel's "generic" asks the squares α², β², γ², δ² to be distinct; we need only α, β, γ, δ distinct, so the result is slightly stronger. Havel's printed discriminant is also confirmed.
- **How it is proved.** A change of variables turns the equations into a line on which the product of three coordinates takes a fixed value. The positive solutions are the roots of a cubic in an interval, and the sign of its discriminant, a quadratic in ς², decides whether there are two or none.
- **Lean.** All three statements and the discriminant are checked, with the equations and Ω taken exactly as printed, with nothing assumed.
- **Earlier claims.** None found. The Pi Mu Epsilon Journal version was not read. Companion of result 148.

### 152. Idempotents that generate the algebra of a Leonard system
Folder: [terwilliger-leonard-split-generation](terwilliger-leonard-split-generation) · [Write-up](terwilliger-leonard-split-generation/writeup.md)

- **Question.** P. Terwilliger, *Two linear transformations each tridiagonal with respect to an eigenbasis of the other; the TD-D canonical form and the LB-UB canonical form*, J. Algebra 291 (2005), [arXiv:math/0304077](https://arxiv.org/abs/math/0304077), Conjecture 28.9, repeated as Conjecture 36.28 in his 2008 notes [arXiv:math/0408390](https://arxiv.org/abs/math/0408390). For a Leonard system with primitive idempotents E\_0, …, E\_d of A and E\*\_0, …, E\*\_d of A\*, and for 0 ≤ r ≤ d, do E\*\_0, …, E\*\_r, E\_r, …, E\_d together generate the whole matrix algebra? Terwilliger proved the cases r = 0 and r = d.
- **Result.** Yes, for every Leonard system over every field and every r.
- **How it is proved.** By hand, in under a page, using only the definition of a Leonard system. Starting from a vector v spanning E\*\_0V, the algebra B they generate gives Bv = V. The same argument for the transposed Leonard system gives every row vector, so B contains every rank-one matrix and hence everything. The proof is short and may be known to experts.
- **Lean.** The statement is checked for Terwilliger's own definition of a Leonard system, with nothing assumed, together with an explicit Leonard system of diameter 2 to show the definition is not empty.
- **Earlier claims.** None found. The companion Conjecture 28.8 was proved by Nomura and Terwilliger (2006). The journal version of the source was not read.

### 153. Tied rogue-taxon placements and the Robinson–Foulds distance
Folder: [rogue-taxa-robinson-foulds](rogue-taxa-robinson-foulds) · [Write-up](rogue-taxa-robinson-foulds/writeup.md)

- **Question.** M. A. Cueto and F. A. Matsen, *Polyhedral geometry of phylogenetic rogue taxa*, Bull. Math. Biol. 73 (2011), [arXiv:1001.5241](https://arxiv.org/abs/1001.5241), end of Section 4. When one taxon is added to a tree metric on a fixed lower tree, several upper trees can share one reduced weight (one cone of the reduced fan), so balanced minimum evolution cannot tell them apart. The authors observed in their example that these tied upper trees, restricted to the lower taxa, all have the same Robinson–Foulds distance to the lower tree, and asked whether this is true in general.
- **Result.** Yes, in a stronger form: tied upper trees display exactly the same splits of the lower tree. The quartet distance can differ, as the paper notes.
- **How it is proved.** A sum of Pauplin weights across a bipartition is at least 1, with equality exactly for the splits of the tree (the split-face inequality of Forcey, Keefe and Sands, re-proved here by induction). Whether the restricted upper tree displays a split of the lower tree is then a function of the reduced weight. This is a short corollary of that lemma, so the result is small.
- **Lean.** Complete: `Rogue.rf_equal`, with the reduced weight as in the paper's eq. (5) and nothing assumed.
- **Earlier claims.** None found.

### 154. The safety radius of NEME tends to 0
Folder: [neme-safety-radius-tends-to-zero](neme-safety-radius-tends-to-zero) · [Write-up](neme-safety-radius-tends-to-zero/writeup.md)

- **Question.** V. Moulton, A. Spillner and T. Wu, *UPGMA and the normalized equidistant minimum evolution problem*, Theoret. Comput. Sci. 721 (2018), [arXiv:1704.00497](https://arxiv.org/abs/1704.00497), last section: they conjecture that the safety radius of tree construction by the normalized equidistant minimum evolution (NEME) score tends to 0 as the number of leaves grows. For comparison, UPGMA has safety radius 1 in this rooted setting.
- **Result.** True, with an O(1/n) upper bound (about 8/n). For every n there are an ultrametric tree T and a perturbation of its distances by less than about 8/n times the shortest edge for which another tree T′ has a strictly smaller NEME score.
- **How it is proved.** Take T = ((T_A, T_B), c) and T′ = (T_A, (T_B, c)), with a = ⌊n/2⌋ leaves in T_A. Lowering D(x, c) for the leaves x of T_B by δ changes the score difference by an explicit amount from the paper's formula (4), which turns negative once δ is of order μ/n.
- **Lean.** Complete: `Neme.neme_safety_radius_tends_to_zero`. The score is defined from the least-squares weighting, and formula (4) is proved, not assumed.
- **Earlier claims.** None found. Pardi, Guillemot and Gascuel (Bull. Math. Biol. 2010) showed that the safety radius of OLS minimum evolution tends to 0 in the unrooted setting; this is the rooted NEME analogue. The journal version was not read.

### 155. Congruent Sturmian factor simplices
Folder: [sturmian-factor-simplices-congruence](sturmian-factor-simplices-congruence) · [Write-up](sturmian-factor-simplices-congruence/writeup.md)

- **Question.** K. O'Bryant, *Sturmian words and the permutation that orders fractional parts*, J. Algebraic Combin. 19 (2004), [arXiv:math/0211200](https://arxiv.org/abs/math/0211200), Section 4. The n + 1 factors of length n of a Sturmian word of slope α are the vertices of a simplex F_n(α) in ℝⁿ of volume 1/n!. He conjectured that F_n(α) and F_n(β) are congruent only when F_n(α) = F_n(β) or F_n(α) = F_n(1 − β), and checked it by computer for small n.
- **Result.** True for every n.
- **How it is proved.** The sum of the squared edge lengths of the simplex is a congruence invariant. It equals Σ_k c_k(n + 1 − c_k), where c_k = ⌊(k+1)α⌋ + ⌊(n−k)α⌋ + 1 counts the factors with a 1 in position k. This sum is symmetric under α ↦ 1 − α and strictly increasing in α across the Farey intervals of order n inside (0, 1/2), so it separates all factor sets except complementary pairs.
- **Lean.** Complete: `OB.obryant_conjecture`, both directions, with nothing assumed.
- **Earlier claims.** None found. O'Bryant's later paper on the sum of the heights of Sturmian factors (arXiv math/0611365) is related but does not treat congruence.

### 156. UPGMA is within a factor n/2 of the minimum NEME score
Folder: [upgma-neme-linear-approximation](upgma-neme-linear-approximation) · [Write-up](upgma-neme-linear-approximation/writeup.md)

- **Question.** V. Moulton, A. Spillner and T. Wu, *UPGMA and the normalized equidistant minimum evolution problem*, Theoret. Comput. Sci. 721 (2018), [arXiv:1704.00497](https://arxiv.org/abs/1704.00497), Section 7: they conjecture that UPGMA always returns a tree whose NEME score is within a factor O(n) of the minimum score. Their Lemma 9 shows that the factor can be as large as n/4.
- **Result.** True with factor n/2, for every non-negative dissimilarity and every tie-breaking, against all rooted trees (vertices with any number of children). So the best factor lies between n/4 and n/2.
- **How it is proved.** UPGMA's score is half the sum of its merge heights, and the heights never decrease. The last k merges cover at least nk/2 pairs of leaves, so Abel summation gives score ≤ (sum of all distances)/n. Every tree scores at least 2/n² times that sum (the paper's Lemma 1(ii)). The argument is short.
- **Lean.** Complete: `Neme.upgma_factor_all_trees`. UPGMA is defined as a process with every tie-breaking allowed, and the score of a general rooted tree is defined from least squares, with formula (3) proved.
- **Earlier claims.** None found. The journal version was not read; the companion result is [154](#154-the-safety-radius-of-neme-tends-to-0).

### 157. 2n − 4 persistent characters determine a rooted binary tree
Folder: [persistent-characters-determine-tree](persistent-characters-determine-tree) · [Write-up](persistent-characters-determine-tree/writeup.md)

- **Question.** K. Wicke and M. Fischer, *Combinatorial views on persistent characters in phylogenetics*, Adv. Appl. Math. 119 (2020), [arXiv:1802.02520](https://arxiv.org/abs/1802.02520). A binary character is persistent on a rooted tree if it can be realized by one 0→1 change followed by at most one 1→0 change. They showed that 2n − 3 characters, with their persistence status, single out any rooted binary tree on n leaves, and conjectured that this bound is never tight.
- **Result.** True: for every n ≥ 4, 2n − 4 characters suffice. For n = 3 no set of characters tells the three trees apart, since every character is persistent on all of them. The exact minimum stays open; by computer it is 3, 4, 6, 7 for n = 4 to 7.
- **How it is proved.** A cluster and its complement for each of the n − 3 nontrivial splits fix the unrooted tree (the paper's Theorem 3). Then two characters built from the children of the root's children, instead of the paper's three, fix the root.
- **Lean.** Complete: `Persist.persistent_2n_minus_4`, with trees given by their clusters and persistence in cluster form, and nothing assumed.
- **Earlier claims.** None found.

### 158. The third term of the p-adic splitting probability
Folder: [p-adic-splitting-probability-third-term](p-adic-splitting-probability-third-term) · [Write-up](p-adic-splitting-probability-third-term/writeup.md)

- **Question.** J. Buhler, D. Goldstein, D. Moews and J. Rosenberg, *The probability that a random monic p-adic polynomial splits*, Experimental Math. 15 (2006), [arXiv:math/0404057](https://arxiv.org/abs/math/0404057). For a prime power q, r\_n is the probability that a random monic polynomial of degree n over a local ring with residue field of size q splits into linear factors; their Section 5 defines r\_n(q) for every q by r\_0 = r\_1 = 1 and F = G^q. Conjecture 9.4 gives the third term of log\_q r\_n for every integer q > 2: −n²/(2(q−1)) − ½ n log\_q n + (½ + W̄\_q(log\_q n)) n + O(1), with W̄\_q continuous of period 1. They proved it for q = 2. Their open question 2 asks whether all zeros of G are real and negative.
- **Result.** Conjecture 9.4 is true for every integer q ≥ 2, and the answer to open question 2 is yes for every integer q ≥ 2. Open question 1 stays open.
- **How it is proved.** G is a limit of polynomials with only real negative zeros, because the map t^n ↦ q^{−C(n+1,2)} t^n is a multiplier sequence (Laguerre, Pólya–Schur). Newton's inequalities then make s\_n = r\_n/q^{C(n+1,2)} strongly log-concave, which gives BGMR's recursion (41) for every q; BGMR had shown that (41) implies Conjecture 9.4.
- **Lean.** Complete for both: `BG.conjecture_9_4_BGMR`, for the sequence of BGMR's Section 5, with the log-concavity, (41) and BGMR's Theorem 8.1 all proved in the file; and `BQ.open_question_2_BGMR`, which shows that G converges everywhere and that each of its zeros is real and negative.
- **Earlier claims.** None found. The reduction of Conjecture 9.4 to (41) is BGMR's.

### 159. Integrality of the negative type gap for weighted Hamming cubes
Folder: [weighted-hamming-cube-negative-type-gap](weighted-hamming-cube-negative-type-gap) · [Write-up](weighted-hamming-cube-negative-type-gap/writeup.md)

- **Question.** I. Doust and A. Weston, *Beyond trees: the metric geometry of subsets of weighted Hamming cubes*, Aequationes Math. 100 (2026), Paper 11, [arXiv:2404.06684](https://arxiv.org/abs/2404.06684), Section 7. For an affinely independent (n+1)-point subset X = {0, x₁, …, x\_n} of a weighted Hamming cube with positive integer weights w\_k, let B̂ be the 0/1 matrix with rows W⁻¹x\_i. A numerical observation of Doust and Weston: (∏ w\_k) det(B̂)² / Γ₁(X) is always an integer, where Γ₁ is the 1-negative type gap. They ask for a meaning of this quantity.
- **Result.** The observation is true. With G = B̂WB̂ᵀ, the quantity equals max over S ⊆ {1, …, n} of the sum of the S × S block of adj(G), an integer.
- **How it is proved.** For 0/1 points, −⟨D\_Xξ, ξ⟩ is twice the Gram form ξ′ᵀGξ′ on zero-sum vectors, and the ℓ₁ norm of a zero-sum vector is 2 max\_S \|1\_Sᵀξ′\|. Cauchy–Schwarz in the G-inner product with the vectors adj(G)1\_S gives Γ₁ = det G / max\_S 1\_Sᵀ adj(G) 1\_S. This gap formula is a special case of R. Wolf's formula for the gap of any finite space of strict p-negative type ([arXiv:1008.0964](https://arxiv.org/abs/1008.0964), Theorem 3.5(2)); the new step is writing it through adj(G), which makes the integrality visible.
- **Lean.** Complete: `DW.gap1_eq` (Γ₁ = det G / M) and `DW.doust_weston_integer` ((∏ w\_k) det(B̂)² / Γ₁ = M), with the points, the ℓ₁ distance matrix and Γ₁ defined as in the paper.
- **Earlier claims.** None found for the integrality. The gap formula itself is Wolf's, specialised.

### 160. Correction to a roundness example for four points on the circle
Folder: [circle-roundness-example-correction](circle-roundness-example-correction) · [Write-up](circle-roundness-example-correction/writeup.md)

- **Question.** I. Doust and A. Weston, *Roundness and generalized roundness of subsets of S¹*, [arXiv:2612.22029](https://arxiv.org/abs/2612.22029) (v1), Example 4.5. On the circle S¹ = [0,2) with the arc-length metric, they state that a tweak of Enflo's four-point example, X = {50, 55, 163, 168}/109, has roundness set [0, a] ∪ [b, c] with a ≈ 1.424 and b, c ≈ 14.6394. (The paper prints Enflo's set {45, 55, 163, 173}/109 again; the inequalities it lists belong to {50, 55, 163, 168}/109.) Their closing remark says that for X\_t = {t, 55/109, 163/109, 2 − t} the upper interval appears to move off to ∞ as t → 53/109, while the lower interval goes to [0, 1].
- **Result.** The upper interval does not exist: X has no roundness p for any p ≥ 14.5, so (by hand, from the full list of conditions) its roundness set is the single interval [0, 1.424…]. The closing remark is false too: for 50/109 ≤ t ≤ 53/109, X\_t has no roundness p for any p ≥ 40. Enflo's own example, also in Example 4.5, is correct. This corrects an example and a remark, not a theorem of the paper.
- **How it is proved.** The paper's definition (2.1) allows b₁ = b₂. With a₁ = t, a₂ = 163/109 and b₁ = b₂ = 2 − t, it requires (55/109 + t)^p ≤ 2(2t)^p + 2(55/109 − t)^p. For t = 50/109 this is 105^p ≤ 2·100^p + 2·5^p, which fails once 1.05^p > 2 + 2·0.05^p, i.e. for p > 14.2067, below b. For Enflo's t = 45/109 the same condition fails only beyond 6.58, above his upper interval.
- **Lean.** Complete for the two main claims: `CircleRound.tweak_no_roundness` (no roundness for p ≥ 29/2) and `CircleRound.fam_no_roundness` (no roundness for p ≥ 40, all t in [50/109, 53/109]), with the arc metric and (2.1) as in the paper. Further result, by hand with high-precision numerics, not in Lean: the lower interval tends to [0, 1.14102…], not [0, 1].
- **Earlier claims.** None found.

### 166. Both gaps around Sparr's classes of matrix monotone functions are nonempty
Folder: [sparr-matrix-monotone-classes-gaps](sparr-matrix-monotone-classes-gaps) · [Write-up](sparr-matrix-monotone-classes-gaps/writeup.md)

- **Question.** G. Sparr (Math. Scand. 47 (1980)) introduced classes M\_n with P\_(n+1) ⊆ M\_n ⊆ P\_n, where P\_n is the class of matrix monotone functions of order n on (0, ∞). Osaka, Silvestrov and Tomiyama (arXiv math/0311072, Remark 3; Math. Scand. 100 (2007)) write that proving P\_n \ M\_n ≠ ∅ and M\_n \ P\_(n+1) ≠ ∅ for arbitrary n "is still an open problem".
- **Result.** Both gaps are nonempty: M\_n \ P\_(n+1) ≠ ∅ for every n ≥ 1, and P\_n \ M\_n ≠ ∅ for every n ≥ 2 (for n = 1, M\_1 = P\_1). The same holds on the bounded intervals [0, a) and (0, a), which the 2007 paper (Definition 5.1) also lists as open, so both its half-line and its bounded-interval questions are settled. The witnesses are explicit rational functions.
- **How it is proved.** Sparr's condition becomes a test against polynomials that are nonnegative on [0, ∞) at 2n points, and P\_n a test against squares at n doubled points. Theorem A uses that M\_n sees only 2n points; Theorem B uses an atom at 0 that squares see and the polynomials u·r(u)² do not.
- **Lean.** Complete (`Sparr.M_not_P`, `Sparr.P_not_M` on (0, ∞); `Sparr.interval_gaps` on [0, a) and (0, a) in `lean-intervals/`), with P\_n defined directly by matrix monotonicity through Mathlib's functional calculus. Only the remark M\_1 = P\_1 is not formalized.
- **Earlier claims.** None found for the open problem. Osaka and Tomiyama (arXiv 0805.1996, Prop. 2.3) state C\_(2n) ⊊ P⁰\_n, which is close but does not formally give Theorem B (see result 167).

### 167. All inclusions between the interpolation classes and the matrix monotone classes are proper
Folder: [aks-interpolation-classes-proper-inclusions](aks-interpolation-classes-proper-inclusions) · [Write-up](aks-interpolation-classes-proper-inclusions/writeup.md)

- **Question.** Y. Ameur, S. Kaijser and S. Silvestrov (J. Operator Theory 57 (2007), Theorem 3.1) proved P⁰\_(n+1) ⊆ C\_(2n+1) ⊆ C\_(2n) ⊆ P⁰\_n, where C\_m are the interpolation classes and P⁰\_n the positive matrix monotone functions of order n, and stated as Conjecture 3.4 that all these inclusions are proper for all n.
- **Result.** The conjecture is true: C\_(2n) ⊊ P⁰\_n, C\_(2n+1) ⊊ C\_(2n) and P⁰\_(n+1) ⊊ C\_(2n+1) for every n ≥ 1, each with an explicit witness built from λ, 1 and λ/(t + λ).
- **How it is proved.** Through the paper's dual form (Lemma 3.6), membership in C\_m becomes a test against polynomials nonnegative on [0, ∞) at m points, and P⁰\_n a test against u·q(u)². Each gap uses one difference between these tests.
- **Lean.** Complete. `AKS.conjecture_3_4'` (in `lean-interpolation-inequality/`) proves all three gaps with C\_m defined by the paper's own interpolation inequality (1.1), with operator norms on ℓ²\_m; nothing is cited. An earlier file, `lean/`, proves them with C\_m in the form of the paper's Corollary 2.4.
- **Earlier claims.** C\_(2n) ⊊ P⁰\_n was stated first by Osaka and Tomiyama (arXiv 0805.1996, Prop. 2.3), credited; we could not complete their argument. None found for the other two inclusions or the conjecture as a whole.

### 168. Subdivided graphs with a theta never have negative type
Folder: [subdivision-negative-type-theta](subdivision-negative-type-theta) · [Write-up](subdivision-negative-type-theta/writeup.md)

- **Question.** Campbell, Hendrey, Lund and Tompkins, *Metric graphs of negative type*, [arXiv:2501.07098](https://arxiv.org/abs/2501.07098), Conjecture 9: no graph with a K\_(2,3) minor has a 3-subdivision whose shortest-path metric is of negative type. They proved this for the 180-subdivision.
- **Result.** True. More generally, for odd k ≥ 3 the k-subdivision of a connected graph that contains a theta (three internally disjoint paths between two vertices) is not of negative type, so for odd k ≥ 3 the k-subdivision has negative type exactly when every block is an edge or a cycle.
- **How it is proved.** The authors' proof for metric graphs (a minimal theta and three points near a branch vertex with their antipodes) works on the vertices of the subdivided graph, because for odd k every antipode is a vertex and the middle ones are subdivision vertices. It gives an explicit six-point witness.
- **Lean.** Complete for Conjecture 9 (`conjecture9`, connected graphs, Mathlib's graph distance). The theorem for odd k ≥ 5 and the characterization (which uses Gupta–Newman–Rabinovich–Sinclair) are by hand only.
- **Earlier claims.** None found.

### 171. A zero entry in the critical vector at the supremal p-negative type
Folder: [supremal-negative-type-critical-vector-zero-entry](supremal-negative-type-critical-vector-zero-entry) · [Write-up](supremal-negative-type-critical-vector-zero-entry/writeup.md)

- **Question.** S. Sánchez, *The p-negative type behaviour of finite metric spaces*, PhD thesis, UNSW Sydney, 2014, Conjecture 6.3.2: if a finite metric space has finite supremal p-negative type ℘ and ⟨A\_℘⁻¹1, 1⟩ = 0, where A\_p = (d(x\_i, x\_j)^p), then the critical vector A\_℘⁻¹1 has no zero entries. This would mean that removing any point strictly raises ℘.
- **Result.** False. The shortest-path metric of a 7-vertex graph (the complete tripartite graph K\_(1,1,4) with a pendant vertex) has ℘ = 1, an invertible distance matrix with determinant 32, and critical vector (½, ½, ½, ½, −1, −1, 0), which sums to 0 and vanishes at the pendant vertex. Among connected graphs with at most 7 vertices there are eight such examples, all on 7 vertices.
- **How it is proved.** A sum of squares shows 1-negative type, the vector (1, 1, 1, 1, −2, −2, 0) gives −24 + 12·2^p > 0 for every p > 1, and the inverse matrix is explicit.
- **Lean.** Complete, with the supremal p-negative type defined as a supremum.
- **Earlier claims.** None found. The thesis's motivation came from metric trees, and the conjecture for metric trees is still open.

### 172. Malamud's necessary conditions for compressions of normal matrices are not sufficient
Folder: [malamud-normal-compression-conditions](malamud-normal-compression-conditions) · [Write-up](malamud-normal-compression-conditions/writeup.md)

- **Question.** S. M. Malamud, *Inverse spectral problem for normal matrices and the Gauss–Lucas theorem* (Trans. Amer. Math. Soc. 2005, [arXiv:math/0304158](https://arxiv.org/abs/math/0304158)), Corollary 3.10, gives necessary conditions (3.9), in terms of unitary-stochastic majorization of the products C\_k, for μ to be the spectrum of a compression of a normal matrix with spectrum λ. Final remark 2: "We do not know whether the relations (3.9) are also sufficient."
- **Result.** Not sufficient. λ = (0, 1, 2, 3) and μ = (3/4, 1/2) satisfy (3.9) for every α and k, with one unitary-stochastic matrix for all α, but no normal 4×4 matrix with spectrum λ has a 2-dimensional compression with spectrum μ. The same works for every n ≥ 4.
- **How it is proved.** Explicit rotations give the majorizations. A normal matrix with real spectrum is Hermitian, and Cauchy interlacing forces the largest eigenvalue of the compression to be at least 1. For real spectra the conditions (3.9) do not force interlacing.
- **Lean.** Complete, with the paper's definitions.
- **Earlier claims.** None found. The counterexample is elementary.

### 179. Genus g partition posets are not rank-symmetric
Folder: [genus-g-partitions-not-rank-symmetric](genus-g-partitions-not-rank-symmetric) · [Write-up](genus-g-partitions-not-rank-symmetric/writeup.md)

- **Question.** M. Yip, *Genus one partitions* (MMath thesis, University of Waterloo, 2006), proved that the posets of genus 0 and genus 1 partitions of [n], ordered by refinement, are rank-symmetric, and conjectured that the poset of genus g partitions is not rank-symmetric for g ≥ 2 and n > 2g + 2 (Conjecture 4.16).
- **Result.** The conjecture is true. There are exactly C(n, 2g + 2) genus g partitions with two blocks (the top rank), but more than that with n − 2g blocks (the bottom rank).
- **How it is proved.** A two-block partition has genus t − 1 when its cyclic word has 2t runs, which counts the top rank. Alternating two-block partitions of any (2g + 2)-set, padded with singletons, give as many partitions at the bottom rank, and the three-block pattern (ab)^g c a c gives one more.
- **Lean.** Complete: the genus is defined by the Euler–Poincaré formula 2g + bk(π) + cyc(α\_π⁻¹ζ) = n + 1, and rank symmetry by equal counts at ranks j and n − 2g − 2 − j.
- **Earlier claims.** None found. Cori and Hetyei, Zuber, Hock and Coquereaux count genus g partitions but do not address rank symmetry.

### 181. Equational laws are not stable in general
Folder: [law-stability](law-stability) · [Write-up](law-stability/writeup.md)

- **Question.** The Equational Theories Project paper (Bolan et al., [arXiv 2512.07087](https://arxiv.org/abs/2512.07087), conclusions) asks: "How 'stable' is a given law E? For instance, if a finite magma satisfies a law E some proportion 1−ε of the time, with ε small, can the magma be perturbed into one that satisfies E exactly?" The same item also asks whether laws are "rigid" or "mutable"; that part is not addressed here.
- **Result.** Not in general. Equations 12 (x = x◇(y◇z)) and 387 (x◇y = (y◇y)◇x) have finite magmas that violate them on a vanishing fraction of assignments but stay far from every exact model, even when elements may be added or removed. The law (x◇y)◇(z◇w) = (x◇(z◇w))◇y has near models in which every equation true in all its finite models holds almost everywhere, yet every injective partial map into any model, finite or infinite, fails on at least 1/200 of the pairs. Equation 2076 is unstable on a fixed set.
- **How it is proved.** Theorem 1 is easy: the few inputs where the law fails (such as x = y) are exactly the ones that carry its consequences, the same mechanism as Kocsis's example. A scan of the project's 4694 laws finds 346 unstable for this reason; this count is a computation, not part of the Lean proof. For Theorem 2 the law says that right multiplication by any product commutes with every right multiplication. In the near models products act on points as x ↦ x + 1, and one element acts by a permutation that almost commutes with x ↦ x + 1 but with x ↦ x + n/2 nowhere; the translations in the table stop errors from accumulating, so a nearby model would have to commute with both. The idea follows A. Ioana ([arXiv 1909.00282](https://arxiv.org/abs/1909.00282)), who proved that groups such as F₂ × Z are not stable in permutations using property (τ); here no expanders are needed. For Equation 2076, finite models of odd size must ignore the second argument.
- **Lean.** Complete for all three theorems (`Eq12.equation12_not_flexibly_stable`, `Eq387.equation387_not_flexibly_stable`, `CentralLaw.law_not_flexibly_stable`, `LawStability.equation2076_not_stable`), standard axioms, nothing assumed.
- **Earlier claims.** Zoltan Kocsis showed on the project's Zulip channel, in the topics "854" (24 October 2024) and "FINITE: 677 -> 255" (17 December 2024), that a *system* of laws can be unstable (min with 0 as identity and x◇x = 0 is almost a group of exponent 2 but far from every group), and asked whether a table on which all consequences of Equation 677 hold with high probability must be near an exact model. Theorem 2 answers the analogue for laws in general; 677 itself stays open. Earlier still, the GitHub repository [ChenKaichen-SCUT/logics](https://github.com/ChenKaichen-SCUT/logics) (20 December 2026; [work7/paper.tex](https://github.com/ChenKaichen-SCUT/logics/blob/HEAD/work7/paper.tex)) states that a law with each variable once on each side is stable precisely when its sides differ by interchanging the root's two children, and unstable otherwise, also when the table may be embedded in a larger finite model. This covers associativity and Theorem 2's law, and the same file treats Equation 12, all for finite targets; [work9/paper.tex](https://github.com/ChenKaichen-SCUT/logics/blob/HEAD/work9/paper.tex) adds that any fixed finite list of consequences can be made to fail rarely in a far table. We read these claims but did not check their proofs in detail. What is extra here: one sequence satisfying every equation true in all finite models almost everywhere, distance to every model including infinite ones with partial maps, Equations 387 and 2076, and Lean. Group-stability literature (Glebsky–Rivera, Arzhantseva–Păunescu, Becker–Lubotzky–Thom, Becker–Lubotzky, Ioana), the Zulip archive, the citing papers, GitHub issues and code were also searched. Which of the 4694 laws are stable stays open.

### 182. Acyclic orientations: the join conjecture is false
Folder: [acyclic-orientations-join-conjecture-counterexample](acyclic-orientations-join-conjecture-counterexample) · [Write-up](acyclic-orientations-join-conjecture-counterexample/writeup.md)

- **Question.** P. J. Cameron, C. A. Glass, K. Rekvényi and R. U. Schumacher, *Acyclic orientations and poly-Bernoulli numbers*, [arXiv 1412.3685](https://arxiv.org/abs/1412.3685) (v3, 2022), Conjecture 3.11: if a(G₁) ≤ a(G₂) then a(G₁ + H) ≤ a(G₂ + H), where a counts acyclic orientations and + is the join. They note that the concavity part of their Conjecture 3.10 would follow from it.
- **Result.** False, with H = K₁ and two graphs on 5 vertices: G₁ = K₄ ∪ K₁ and G₂ = a triangle with two pendant edges at one vertex. Both have 24 acyclic orientations, but their joins with K₁ have 240 and 216. The strict version also fails inside the authors' class: a(K(4,1,1,1,1)) = 15000 < 15402 = a(K(3,3,2)), but after joining K₁ the counts are 155520 > 154896. Their Conjecture 3.10 stays open.
- **How it is proved.** Adding a vertex whose neighbourhood is a clique of size k multiplies a(G) by k + 1 (Stanley's a(G) = \|P\_G(−1)\|), which gives all four counts by hand. The multipartite values were computed by Stanley's formula and independently by deletion–contraction.
- **Lean.** Complete for the 5-vertex counterexample (`AO.conjecture_3_11_false`, the four counts checked by the kernel with `decide +kernel`), standard axioms. The multipartite examples are not in Lean.
- **Earlier claims.** None found. Google DeepMind's Lean formalization of the paper (December 2026) still states Conjecture 3.11 as open. Searched: GitHub issues and code, the 18 citing works (those on arXiv in full text), indexes of AI-written preprints and results. Schumacher's thesis was not read.

### 183. A non-composite polynomial with neither additive nor multiplicative structure that is not an almost strong expander
Folder: [tao-expanding-polynomials-footnote](tao-expanding-polynomials-footnote) · [Write-up](tao-expanding-polynomials-footnote/writeup.md)

- **Question.** T. Tao, *Expanding polynomials over finite fields of large characteristic, and a regularity lemma for definable sets* ([arXiv 1211.2894](https://arxiv.org/abs/1211.2894)), two footnotes in Section 1: "We were unable to either exhibit or rule out an example of a polynomial P obeying (pgh) but not (pmult)", and whether "there exists a non-composite polynomial P which is a moderate expander but not a strong expander", which he reduces to finding a non-composite polynomial obeying an algebraic constraint without additive or multiplicative structure.
- **Result.** P(u, v) = uv(u + v + 1)² answers both. P(x², y²) = (xy(x² + y² + 1))², so (pgh) holds, while P has neither multiplicative nor additive structure and is not composite (characteristic not 2). Over F\_q with q odd, the nonzero squares give \|P(A, A)\| ≤ (q + 1)/2, so P is not an almost strong expander, yet Tao's moderate expansion theorem applies to it.
- **How it is proved.** Substituting u = 0, u = 1 and the line v = −1 − u into one-variable polynomials and comparing degrees rules out each structure. P maps squares to squares.
- **Lean.** First footnote: full Lean (`TaoPgh.identity`, `TaoPgh.not_mult`, `TaoPgh.not_add`, `TaoPgh.not_composite`, for all Q, F₁, F₂ over any field; non-composite in characteristic other than 2), standard axioms. Second footnote: by hand, via Tao's moderate expansion theorem.
- **Earlier claims.** None found. Searched: GitHub issues and code (one repository works on other remarks of this paper, not these footnotes), the works citing the paper (those on arXiv in full text), and web searches for the footnotes' wording. The example is elementary, so an unpublished or folklore answer is possible.

### 184. Domination in Knödel graphs: Conjecture 4.1 is false
Folder: [knodel-domination-conjecture-counterexample](knodel-domination-conjecture-counterexample) · [Write-up](knodel-domination-conjecture-counterexample/writeup.md)

- **Question.** J. Racicot and G. Rosso, *Domination in Knödel graphs*, Discrete Math. Theor. Comput. Sci. 24(1) (2022), [arXiv 2102.00505](https://arxiv.org/abs/2102.00505), Conjecture 4.1: for even n and an odd prime p ≤ ⌈log₂ n⌉ with 2 a primitive root mod p, γ(KG\_n) ≤ ⌈n/p⌉.
- **Result.** False. For n = 24 and p = 5 it gives γ(KG₂₄) ≤ 5, but γ(KG₂₄) = 6. It fails for infinitely many n. By computer, the smallest counterexample is n = 22, and the failures up to 80 are n = 22, 24, 26, 28 and 34.
- **How it is proved.** KG₂₄ is 4-regular and bipartite, with 12 even and 12 odd vertices. A dominating set with d\_E even and d\_O odd vertices needs 12 ≤ d\_E + 4d\_O and 12 ≤ d\_O + 4d\_E, which is impossible when d\_E + d\_O ≤ 5. The infinite family is the paper's own Corollary 3.6.
- **Lean.** Complete for n = 24 (`Knodel.conjecture41_false`, the conjecture stated as in the paper), standard axioms. The infinite family and n = 22 are not in Lean.
- **Earlier claims. Not a new value.** The paper's own Corollary 3.6 already implies these counterexamples, but the paper does not note the conflict. Google DeepMind's Lean formalization of the paper (formal-papers-2021) proves γ(KG₂₄) = 6. Next to it, the formalization states Conjecture 4.1 as an open proposition without noting the clash, and as of 29 December 2026 its README lists the conjecture as open. This entry points out the contradiction and gives the short proof. No refutation was found in GitHub issues, pull requests or code, in indexes of AI-written preprints and results, or in the paper's citers.

### 185. Edge dimension and fractional edge dimension: Question 3.11 of Yi, second part, is false
Folder: [edge-dimension-fractional-question-3-11](edge-dimension-fractional-question-3-11) · [Write-up](edge-dimension-fractional-question-3-11/writeup.md)

- **Question.** E. Yi, *On the edge dimension and fractional edge dimension of graphs*, Discrete Math. Algorithms Appl. (2022), [arXiv 2103.07375](https://arxiv.org/abs/2103.07375), Question 3.11: does dim(G) > edim(G) imply dim\_f(G) ≥ edim\_f(G), and does dim(G) < edim(G) imply dim\_f(G) ≤ edim\_f(G)?
- **Result.** The second implication is false. The connected graph on 0, …, 8 with edges 05, 07, 08, 16, 17, 26, 28, 36, 38, 48, 57, 58 has dim = 3 < edim = 4 but dim\_f = 3 > edim\_f = 5/2. No counterexample has 8 or fewer vertices. The first implication holds for all connected graphs on at most 9 vertices and stays open. Question 3.10 (both parts) is answered yes by small examples, computed and not in Lean.
- **How it is proved.** Finite checks of resolving sets give dim and edim. For the fractional values, three disjoint sets R{x,y} covering all vertices force dim\_f ≥ 3, the weight 1/2 on five vertices gives edim\_f ≤ 5/2, and a combination of four edge-pair constraints gives edim\_f ≥ 5/2.
- **Lean.** Complete for the counterexample (`EdgeDim.question_3_11`, `EdgeDim.question_3_11_false`), with distances from Mathlib's `SimpleGraph.dist` and the fractional dimensions as real infima, standard axioms.
- **Earlier claims.** None found. Google DeepMind's Lean formalization of the paper (formal-papers-2021) lists Questions 3.10 and 3.11 as open. Searched: the 8 citing works (the survey arXiv 2107.04877 in full text, the others by abstract), GitHub issues, pull requests and code, indexes of AI-written preprints and results.

### 186. Ehrhart polynomial roots are not bounded by the successive minima in mean square
Folder: [ehrhart-roots-successive-minima-squares](ehrhart-roots-successive-minima-squares) · [Write-up](ehrhart-roots-successive-minima-squares/writeup.md)

- **Question.** M. Henk, A. Schürmann and J. M. Wills, *Ehrhart polynomials and successive minima*, Mathematika 52 (2005), [arXiv math/0507528](https://arxiv.org/abs/math/0507528), Problem 5.1: for a 0-symmetric lattice polytope P in ℝⁿ with Ehrhart polynomial ∏(1 + s/γᵢ) and successive minima λᵢ, is Σ γᵢ² ≤ Σ (λᵢ/2)²? They prove the linear version Σ γᵢ ≤ Σ λᵢ/2 and the squared version in the plane.
- **Result.** No, in every dimension n ≥ 3. P = conv{±e₁, ±e₂, ±(1,1,9)} has Ehrhart polynomial 12k³ + 3k² − 3k + 1 and λ = (1/3, 1, 1), so Σ γᵢ² = 9/16 > 19/36. The polytopes conv{±e₁, ±e₂, ±(1,1,c)} fail for c = 9, 11 and every c ≥ 12, and products with cubes [−1,1]^m give counterexamples in every higher dimension.
- **How it is proved.** The polytope is a linear image of the cross-polytope with gauge (|cx₁ − x₃| + |cx₂ − x₃| + |x₃|)/c, which pins down its lattice points and successive minima. The Ehrhart coefficients follow from the lattice point counts of P and its interior (reciprocity); the negative coefficient G₁ drives the failure.
- **Lean.** The counterexample in dimension 3, which answers the problem as asked, is complete (`HSW.problem_5_1_fails`, `HSW.problem_5_1_counterexample`): the lattice point count of kP for every k, the γᵢ as roots, and the successive minima from the paper's definitions, standard axioms. The family and the extension to n ≥ 4 are by hand.
- **Earlier claims.** None found. Searched: the 62 citing works (the 31 on arXiv in full text), Bey–Henk–Wills and the Aliev–Henk survey, GitHub issues, pull requests and code, indexes of AI-written preprints and results.


### 187. Elkies' Conjecture B on lattice densities holds exactly when n < √k
Folder: [elkies-conjecture-b-lattice-density](elkies-conjecture-b-lattice-density) · [Write-up](elkies-conjecture-b-lattice-density/writeup.md)

- **Question.** N. D. Elkies, *The still-Life density problem and its generalizations*, [arXiv math/9905194](https://arxiv.org/abs/math/9905194) (1999), Section 5: Δₖ(n) is the largest upper density of a set S ⊆ ℤᵏ in which every point has at most n neighbours (points at distance 1) in S. Conjecture B: Δₖ(n) = 1/2 whenever 0 ≤ n < k.
- **Result.** The conjecture holds exactly when n² < k, and fails for every k ≥ 3 and ⌈√k⌉ ≤ n < k, with Δₖ(n) ≥ 1/2 + 6⁻ᵏ; the first failure is Δ₃(2) ≥ 109/216, the case Elkies singles out. A second family gives Δₖ(n) ≥ 2(n+1)/(3(k+1)), for example Δ₄(3) ≥ 8/15, and Δₖ(k−1) → 2/3.
- **Further result: Δ₄(5) < 8/11.** Elkies wrote that "it seems unlikely that Δ₄(5) = 8/11". Indeed 7/10 ≤ Δ₄(5) ≤ 8/11 − 1/2816 ([write-up](elkies-conjecture-b-lattice-density/delta-4-5/writeup.md)); the earlier bounds were 2/3 ≤ Δ₄(5) ≤ 8/11. Equivalently, ℤ⁴ has no perfect 2-colouring with matrix [[0, 8], [3, 5]] (an independent set whose every other point has exactly 3 neighbours in it). The upper bound counts slack in Elkies' edge count; a SAT computation shows that every 4⁴ block contains a point with slack, and its LRAT certificate is checked by the Lean kernel through Mathlib's checker. The lower bound is a periodic set of density 7/10. Lean: complete, `Elkies.Delta_4_5_bounds` and `Elkies.Delta_4_5_lt` in `delta-4-5/lean`, same definitions, standard axioms. Earlier claims: none found. One paper on these colourings in every dimension (Dorbec, Gravier, Honkala and Mollard, 2009) could not be read.
- **How it is proved.** Both halves rest on known theorems. For n < √k, a set of density above 1/2 puts more than half of some unit cube x + {0,1}ᵏ in S, and Huang's sensitivity theorem gives a point with at least √k neighbours; Potechin and Tsang (arXiv 2003.13166, Corollary 2.3) did the same for tori. For n ≥ √k, the Chung–Füredi–Graham–Seymour construction carried over to the torus (ℤ/6)ᵏ (as in García-Marco–Knauer, JCTB 2022, Corollary 6.7) has 6ᵏ/2 + 1 points with induced degree at most n, and its periodic lift works in ℤᵏ. The second family is a union of cosets of a subgroup of index 3(k+1). What is new is the link to Elkies' question, the explicit sets and the second family.
- **Lean.** Complete from Elkies' own definitions (`Elkies.conjectureB_iff`, `Elkies.conjectureB_false`, `Elkies.Delta_ge_family`), standard axioms. Huang's theorem is included as a copy of Mathlib's `Archive/Sensitivity.lean` (Apache 2.0), not assumed.
- **Earlier claims.** No statement linking Conjecture B to sensitivity was found; credit for the mathematics belongs to the papers above. Searched: Potechin–Tsang and García-Marco–Knauer in full, the 11 works citing Elkies' paper (those on arXiv in full text), the 10 citing García-Marco–Knauer (the nine on arXiv in full text), recent works citing Huang, GitHub issues, pull requests, code and READMEs, indexes of AI-written preprints and results. The 1998 book version of Elkies' paper was not read.

### 193. Kashiwabara's conjecture fails for every complete bipartite league K\_{k,k} with k ≥ 5
Folder: [kashiwabara-bipartite-hap-counterexample](kashiwabara-bipartite-hap-counterexample) · [Write-up](kashiwabara-bipartite-hap-counterexample/writeup.md)

- **Question.** K. Kashiwabara, *Scheduling partial round robin tournaments subject to home away pattern sets*, Electron. J. Combin. 16 (2009) R55, [arXiv 0809.3682](https://arxiv.org/abs/0809.3682), extends Briskorn's question to leagues where only the pairs of a regular graph G meet: G is B-factorizable if every home-away table whose linear relaxation is feasible has a schedule. He proved this for K\_{3,3} and K\_{4,4} and conjectured it for every K\_{k,k} (Conjecture 21).
- **Result.** False for every k ≥ 5, so K\_{k,k} is B-factorizable exactly when k ≤ 4. For k = 5 an explicit table on five days has a half-integral fractional schedule but no schedule.
- **How it is proved.** A schedule is a k × k Latin square of days whose cells must be allowed pairs; for k = 5 an exhaustive search over the 12 allowed matchings per day finds none. A padding construction carries the k = 5 table to every k ≥ 10 (on the new days all old teams are at home, so old pairs can only meet on old days). Tables for k = 6 to 9 were grown from the k = 5 table one step at a time; for k = 9 a SAT refutation replaces the search.
- **Lean.** Complete: `not_B_factorizable` in `lean/HAPAll.lean` proves that every k ≥ 5 has a table with a non-negative rational fractional schedule and no schedule; standard axioms. For k = 9, an LRAT certificate (`lean/hap9.lrat`) is checked by the Lean kernel through Mathlib's checker. The separate files cover k = 5 (`HAPBipartite.lean`), every k ≥ 10 (`HAPPad.lean`) and k = 6 to 9.
- **Earlier claims.** None found for bipartite leagues. Briskorn's conjecture for complete leagues was refuted by P. Garcia-Milà, *A 26-team counterexample for home-away pattern sets*, Zenodo, 23 December 2026, [doi 10.5281/zenodo.25568263](https://doi.org/10.5281/zenodo.25568263); its full text does not treat complete bipartite leagues or Conjecture 21. Kashiwabara's own paper has a cubic bipartite graph that is not B-factorizable (Example 24). Searched: the journal version of the source, all citing works, recent work on home-away patterns and on bipartite tournaments, GitHub code and issues, Zenodo, indexes of AI-written preprints and results.

### 194. Jimbo's conjecture on Eulerian recurrent lengths fails for K\_15
Folder: [eulerian-recurrent-length-k15](eulerian-recurrent-length-k15) · [Write-up](eulerian-recurrent-length-k15/writeup.md)

- **Question.** The Eulerian recurrent length e(G) is the largest possible length of the shortest subcycle of an Eulerian circuit of G (the shortest stretch between two visits to the same vertex). The same quantity is the "spread" of Ramírez-Alfonsín (Discrete Math. 1997) and the largest "girth" of an Euler tour of Oksimets (Graphs Combin. 2005). For odd n ≥ 15, n − 4 ≤ e(Kₙ) ≤ n − 3, and e(Kₙ) = n − 3 for n = 7 to 13 by computer. S. Jimbo conjectured e(Kₙ) = n − 4 for every odd n ≥ 15 (RIMS Kôkyûroku 2051, 2017, and earlier papers); a 2022 paper of Jimbo and coauthors states e(K\_15) = 11 as a separate conjecture and reports that a computer search for a girth-12 circuit could not be completed.
- **Result.** False at n = 15: K\_15 has an Eulerian circuit in which any two visits to the same vertex are at least 12 steps apart, so e(K\_15) ≥ 12 = n − 3. With the upper bound e(Kₙ) ≤ n − 3 (Jimbo; Jimbo–Maruoka, WALCOM 2019) this gives e(K\_15) = 12, but that equality rests on the cited bound, whose proof was not read here. Other odd n ≥ 17 are open.
- **How it is proved.** The circuit has a symmetry of order 5, made of three 5-cycles on the vertices: it is fixed by its first 21 vertices, each of the 21 edge orbits is used once per block, and a randomized backtracking search finds such circuits in seconds. The circuit is printed in the write-up.
- **Lean.** Complete for e(K\_15) ≥ 12: `ERL15.steps_are_edges`, `ERL15.each_edge_once` and `ERL15.gap_ge_12` in `lean/ERL15.lean`, checked by `decide +kernel`; standard axioms. The upper bound is not in Lean.
- **Earlier claims.** None found. Searched: the works citing Jimbo's papers and Oksimets 2005 (including Tan's 2018 thesis and arXiv 1910.02819), applied papers on encoded readout of particle detectors that use these circuits (they quote n − 4), GitHub issues, code and READMEs, Zenodo and DataCite, indexes of AI-written preprints and results. Only the abstracts of Oksimets 2005 and of the WALCOM 2019 paper were read; Ramírez-Alfonsín 1997 and Jimbo's 2015 paper were not.

### 195. Burstein pattern-count inequalities: the variance-ratio conjecture and strictness for words
Folder: [burstein-pattern-variance-inequalities](burstein-pattern-variance-inequalities) · [Write-up](burstein-pattern-variance-inequalities/writeup.md)

- **Question.** A. Burstein, *Pattern containment and combinatorial inequalities*, arXiv math/0206078 (2002). With [i,j]ₘ = C(i+j, i)·C(2m−i−j, m−i), his Theorem 1 says Σ [i,j]ₘ[τi,τj]ₘ ≥ C(2m+1, m)² for every permutation τ of {0,…,m}; the difference is a positive multiple of the leading coefficient of the variance of the number of copies of τ in a random permutation. Conjecture 1: the inequality is strict for m > 0. Conjecture 2: the minimum of the difference over τ, divided by its maximum, tends to 0. After his Theorem 2 (the same inequality for patterns in words, τ onto {0,…,l}) he writes: "We conjecture, however, that the strict inequality holds if l > 0."
- **Result.** Conjecture 2 and the word conjecture are both true. Conjecture 1 was already proved by Burstein and Hästö (2004), and again by Bóna (2007) and by Janson, Nakamura and Zeilberger (2015); here it also follows as the case l = m of the word theorem.
- **How it is proved.** The matrix of the [i,j]ₘ is positive definite (a Schur product of two Pascal Gram matrices) with constant row sums, so after centring it is positive semidefinite with kernel spanned by the all-ones vector. The difference then becomes a trace of a product of positive semidefinite matrices, which gives strictness, including for words. For Conjecture 2 the maximum is the squared Frobenius norm of the centred matrix, the average over all permutations is (4ᵐ − C(2m+1, m))²/m, and the diagonal entries bound the norm from below by a constant times 16ᵐ log m / m.
- **Lean.** Complete: `BU.word_conjecture`, `BU.conjecture2` and `BU.conjecture1` in `lean/BursteinInequalities.lean`, with the paper's [i,j]ₘ and the maximum and minimum over the symmetric group; nothing assumed (Vandermonde and the central-binomial sums are proved); standard axioms.
- **Earlier claims.** Conjecture 1 is Lemma 4.3 of A. Burstein and P. Hästö, *Packing sets of patterns* (arXiv math/0409244, 2004; European J. Combin. 31 (2010)), proved by the same trace idea. It was proved again by M. Bóna (arXiv 0712.2792, 2007, Proposition 1: the variance lower bound for every pattern) and as Theorem 4.4 of Janson, Nakamura and Zeilberger (J. Comb. 6 (2015)). Burstein and Hästö note that their method gives only a weaker bound for words, and ask which permutations give the minimum. Nothing found for Conjecture 2 or the word conjecture. Searched: works citing Burstein–Hästö and Burstein's later papers by title, Even-Zohar, Dimitrov–Khare, Hamaker–Rhoades, Bóna, GitHub issues, code and READMEs, DataCite, indexes of AI-written preprints and results.

### 196. The d-rigidity matroid of a represented matroid is not a combinatorial invariant
Folder: [dmr-matroid-rigidity-invariance](dmr-matroid-rigidity-invariance) · [Write-up](dmr-matroid-rigidity-invariance/writeup.md)

- **Question.** M. Develin, J. L. Martin and V. Reiner, *Rigidity theory for matroids*, arXiv math/0503050 (2005); Comment. Math. Helv. 82 (2007). For a matroid M represented by vectors v₁, …, vₙ in Fʳ and a d × r matrix φ of independent transcendentals, the d-rigidity matroid R\_d(M) is the matroid of the vectors vᵢ ⊗ φ(vᵢ) (Definition 2.3). Question 8.2, repeated as Problem 4: "Is R\_d(M) a combinatorial invariant of M, or does it depend on the choice of field F and the particular representation {v₁, …, vₙ} of M in Fʳ?" The answer is yes for d = 2.
- **Result.** No, for every d ≥ 3. The uniform matroid U\_{3,6} has two representations over ℚ, the six points (1, t, t²), t = 0, …, 5, on the conic y² = xz, and six points in general position not on a conic, whose d-rigidity matroids differ: the whole ground set is dependent for the first and independent for the second.
- **How it is proved.** For d ≥ r the rigidity matroid is the matroid of the symmetric squares vᵢvᵢᵀ, since vᵢ ⊗ φ(vᵢ) = (I ⊗ φ)(vᵢ ⊗ vᵢ). Six points impose dependent conditions on conics exactly when they lie on one. The Lean proof works straight from Definition 2.3: the coefficients 1, −5, 10, −10, 5, −1 give the dependence, and a 6 × 6 minor, specialised to φ = (I₃ | 0)ᵀ, gives the independence.
- **Lean.** Complete: `DMR.question_8_2` in `lean/DMRRigidityMatroid.lean`, for every d ≥ 3, over the fraction field of the polynomial ring in the 3d entries of φ; both sets are shown to represent U\_{3,6}; nothing assumed; standard axioms.
- **Earlier claims.** None found. The published version still lists the question as open. Symmetric and tensor products of matroids are classically known not to be determined by the matroids, so the answer is small. Searched: the 8 works citing the paper (full text where on arXiv), recent papers on symmetric tensor and rigidity matroids (arXiv 2405.00778, 2503.14780, 2609.16747), GitHub issues, code and READMEs, DataCite, indexes of AI-written preprints and results.

### 197. A 3-generator lattice of relatively convex sets with infinite chains both ways and an infinite antichain
Folder: [bergman-three-generator-convex-lattice](bergman-three-generator-convex-lattice) · [Write-up](bergman-three-generator-convex-lattice/writeup.md)

- **Question.** G. M. Bergman, *On lattices of convex sets in Rⁿ*, arXiv math/0409288 (2004); Algebra Universalis 53 (2005), end of Section 12: "I do not know any examples of 3-generator lattices of convex sets (relative or absolute) that have both infinite ascending and descending chains, or that have infinite antichains." For S ⊆ ℝⁿ, RelConv(S) is the lattice of subsets x ⊆ S with conv(x) ∩ S = x.
- **Result.** An example for relatively convex sets, in ℝ⁴: S is a union of ten segments through the origin, and three relatively convex subsets X1, X2, X3 generate a sublattice of RelConv(S) with an infinite strictly ascending chain, an infinite strictly descending chain and an infinite antichain. The absolute case (sublattices of Conv(ℝⁿ) generated by 3 convex sets) and the planar relative case stay open.
- **How it is proved.** ℝ⁴ is split into two planes. One carries Bergman's "snowflake" (a descending chain) and the other his ascending example. For sets containing the origin, relative convexity in S splits into the two planes, so the sublattice is computed factor by factor; combining a term that descends in one factor with one that ascends in the other gives the antichain. `check.py` recomputes the chains exactly.
- **Lean.** Complete: `Bergman.bergman_three_generators` in `lean/BergmanThreeGenerators.lean`, with real convex hulls (`join x y = convexHull ℝ (x ∪ y) ∩ S`): every member of the generated family is relatively convex in S, and there are strictly increasing, strictly decreasing and pairwise incomparable sequences in it; standard axioms.
- **Earlier claims.** None found. The journal version has the same remark, and Bergman's list of papers gives no update. Searched: the full text of every citing work on arXiv (including Adaricheva, Wehrung, Semenova–Wehrung, Czédli–Kincses and Cardó 2026), GitHub issues, code and READMEs, DataCite, indexes of AI-written preprints and results.

### 198. Lengths of matrix algebras generated by Lie algebra representations
Folder: [lie-representation-matrix-length](lie-representation-matrix-length) · [Write-up](lie-representation-matrix-length/writeup.md)

- **Question.** D. Constantine and M. Darnall, *Lengths of finite dimensional representations of PBW algebras*, arXiv math/0309403; Linear Algebra Appl. 395 (2005). The length of a set Σ of n × n matrices is the least m such that products of at most m elements of Σ span the algebra Σ generates. The paper proves Paz's bound 2n − 2 for sets with a modified PBW property, says that for representations of Lie algebras the length is bounded by 2n − 3, and leaves "as an open question whether the bound of 2n − 3 is sharp for representations of Lie algebras."
- **Result.** In characteristic 0, or characteristic greater than n, every Lie algebra of n × n matrices has length at most n − 1, and n − 1 is attained; so for n ≥ 3 the bound 2n − 3 is never attained. In characteristic p the claimed bound fails: for n = p, X = diag(0, 1, …, p − 1) and the cyclic shift Y satisfy XY − YX = Y, generate all of M\_p, and have length 2p − 2. Characteristic p ≤ n other than n = p stays open.
- **How it is proved.** Products of n elements of a Lie algebra are symmetric modulo shorter products, and polarizing the Cayley–Hamilton identity gives n!·x₁⋯xₙ in the span of shorter products. The characteristic-p example uses a basis of M\_p made of the matrices YʲXⁱ. The characteristic-0 argument is short and may well be folklore, but we found it written down nowhere for this question. `check.py` checks both theorems in small cases with exact arithmetic.
- **Lean.** Complete: `LieLength.length_le` (the bound n − 1 whenever n! ≠ 0 in the field), `LieLength.length_lt_two_mul_sub_three` and `LieLength.charP_counterexample` (every prime p, over ZMod p) in `lean/LieRepresentationLength.lean`; standard axioms.
- **Earlier claims.** None found. The published LAA wording was not read and may differ from arXiv v1. Searched: the works citing the paper (the Guterman–Markova line on lengths and Liu et al. 2025), later papers on Paz's conjecture, repositories on Paz's conjecture, GitHub issues, code and READMEs, DataCite, indexes of AI-written preprints and results.

### 199. Invertibility is not enough for generalized symmetric word equations
Folder: [hillar-johnson-generalized-word-invertible](hillar-johnson-generalized-word-invertible) · [Write-up](hillar-johnson-generalized-word-invertible/writeup.md)

- **Question.** C. Hillar and C. R. Johnson, *Symmetric word equations in two positive definite letters*, Proc. Amer. Math. Soc. 132 (2004), arXiv math/0209399, Section 7. Their Theorem 7.1 says that W(A) = A^{p₁} C₁ A^{p₂} C₂ ⋯ C₂\* A^{p₂} C₁\* A^{p₁} = P has a positive definite solution A for every positive definite P when every C\_i is completely invertible (0 is not in its numerical range). They write: "We have no example showing that complete invertibility cannot be replaced by invertibility."
- **Result.** Such an example: with σ the 2 × 2 swap matrix (invertible, but 0 is in its numerical range), A σ A² σ\* A = diag(1, 4) has no positive definite solution, complex or real. As a further result, by hand and not in Lean: for one matrix C and exponents with p₂ < 2p₁, invertibility of C is enough, so the example sits on the borderline p₂ = 2p₁. The case p₂ > 2p₁ and the case of several C\_i stay open.
- **How it is proved.** For A = [[a, w], [w̄, d]] with w = b + iz, W₁₁ − W₂₂ = 4b²(a² − d²) and W₁₂ = 2b(a + d)(ad + w²); neither b = 0 nor b ≠ 0 can give diag(1, 4). The map is not proper (A = diag(L, 1/L) gives W = I), which is why the degree argument breaks. The complement uses the Brouwer-degree method of Armstrong and Hillar with an eigenvalue estimate. `check.py` checks the formulas and the numerics.
- **Lean.** Complete for the example: `HJWord.hillar_johnson_invertible_not_enough` in `lean/HillarJohnsonWord.lean` (σ is a unit, 0 is in its numerical range, P is positive definite, and no positive definite A solves the equation); standard axioms. The complement for p₂ < 2p₁ is by hand.
- **Earlier claims.** None found. Searched: the works citing the paper (including Armstrong–Hillar 2007, Lawson–Lim 2006 and Netzer–Thom 2017, which treat other settings), GitHub issues, code and READMEs, DataCite, indexes of AI-written preprints and results. The example is elementary, so an expert may know it.

### 200. A rank-one projection that restricts to the trace on a real spin factor
Folder: [spin-factor-trace-projection-real-case](spin-factor-trace-projection-real-case) · [Write-up](spin-factor-trace-projection-real-case/writeup.md)

- **Question.** E. Størmer, *A decomposition theorem for positive maps, and the projection onto a spin factor*, arXiv 1308.3332 (Math. Scand. 2016), end of Section 2. V\_{2n} is the spin factor spanned by 1 and 2n anticommuting symmetries s\_1, …, s\_{2n}, and A\_{2n} is the reversible Jordan algebra containing it. When A\_{2n} is of real type, Størmer left open "whether there is n such that Tr(p.) can be a trace on V\_{2n} for a 1-dimensional projection p ∈ A\_{2n}".
- **Result.** Yes. At n = 4 there is such a p, and by hand such a p exists exactly when n ≡ 0 or 1 (mod 4) and n ≥ 4 (the real-type cases other than n = 1, where Størmer showed it fails). The key fact is classical: Ferus, Karcher and Münzner (Math. Z. 177, 1981, Section 4.2(ii)) proved that for a Clifford system P\_0, …, P\_m on R^{2l} with l − m − 1 ≥ 0, some unit vector x has ⟨P\_i x, x⟩ = 0 for all i (the focal set of their isoparametric hypersurfaces is non-empty). The new parts are the link to Størmer's question, a short self-contained proof under weaker hypotheses, and the explicit n = 4 example in Lean.
- **How it is proved.** Split R^N into the ±1 eigenspaces of one symmetry. The others map a unit vector y of one eigenspace into the other, and k − 1 < N/2 leaves room for a unit x there orthogonal to all of them; v = (x + y)/√2 works, and p = vvᵀ. The classification by n mod 4 uses the periodicity of real Clifford algebras (Hanche-Olsen–Størmer, *Jordan Operator Algebras*, Ch. 6).
- **Lean.** `SpinTrace.exists_isotropic` (the general theorem, on any finite-dimensional real inner product space) in `lean/SpinTrace.lean`, and `SpinN4.stormer_question_n4_mem` in `lean/SpinN4.lean`: eight anticommuting real symmetric 16 × 16 symmetries, a real rank-one projection p with Tr(p s\_j) = 0 for every j, and p written as a combination of symmetrized words in the s\_j, so p lies in A\_8. Standard axioms; SpinN4.lean takes about 6 to 7 minutes to compile. By hand: the classification for all n.
- **Earlier claims.** The key theorem is Ferus–Karcher–Münzner's. No earlier answer to Størmer's question was found. Searched: the works citing the paper, the Clifford-system and isoparametric literature, GitHub issues, code and READMEs, indexes of AI-written preprints and results. The Math. Scand. text and the Zenodo survey 25633636 were not read in full.

### 201. Seven equidistant points in five-dimensional ℓ\_p space

Folder: [swanepoel-kusner-equilateral-d5](swanepoel-kusner-equilateral-d5) · [Write-up](swanepoel-kusner-equilateral-d5/writeup.md)

- **Question.** Kusner asked whether ℓ\_p^d (1 < p < ∞) has at most d + 1 points at equal mutual distances. K. J. Swanepoel, "A problem of Kusner on equilateral sets" (Arch. Math. 83, 2004; arXiv math/0309317), gave counterexamples for 1 < p < 2 in dimension 4 and in every dimension from 6 on, and left dimensions 3 and 5 open.
- **Result.** In dimension 5 the answer is again no: seven points of ℓ\_p^5 are pairwise at distance 2, where p\* ≈ 1.428379749 is the root in [4/3, 3/2] of G(p) = 1 + ((2^p − 3/2)^{1/p} + (2^p − 5/2)^{1/p})^p − 2^p. A family of seven-point sets covers every p in (1, p\* − 10⁻⁸] (the last sliver below p\* only numerically). Dimension 3 stays open.
- **How it is proved.** The set is the direct sum of a regular tetrahedron in R³ (four vertices of a cube) and an equilateral triangle in R², scaled so that the cross distances match; the 21 distance equations reduce to G(p) = 0. The family uses a parameter λ chosen by hand on (1, log₂(5/2)] and by an interval-arithmetic sign check of G on [log₂(5/2), p\* − 10⁻⁸].
- **Lean.** `KusnerEq.swanepoel_d5` gives p in (1, 2) and seven points of Mathlib's `PiLp p (Fin 5 → ℝ)` at pairwise distance 2; `KusnerEq.swanepoel_d5_card` states it as a set of size 7. The root comes from the intermediate value theorem with rational sign checks. The family over a range of p is by hand only.
- **Earlier claims.** None found. Later work on Kusner's conjecture (Chalmers, arXiv 2608.14013; Ge–Xu–Zhou, arXiv 2606.03987; Chalmers–Ziegler, arXiv 2612.20038) treats p > 2, p = 1 or large dimensions.

### 202. Isomorphic coloring complexes force isomorphic graphs on five or more vertices

Folder: [steingrimsson-coloring-complex-isomorphism](steingrimsson-coloring-complex-isomorphism) · [Write-up](steingrimsson-coloring-complex-isomorphism/writeup.md)

- **Question.** E. Steingrímsson, "The coloring ideal and coloring complex of a graph" (J. Algebraic Combin. 14, 2001; arXiv math/0104063), Section 3: two graphs with two edges on n ≥ 4 vertices have isomorphic coloring complexes. "Although these are the only examples we know of non-isomorphic graphs with isomorphic coloring complexes we do not know what the situation is in general."
- **Result.** If two graphs on d ≥ 5 vertices have isomorphic coloring complexes, the graphs are isomorphic. For d = 4 the paper's pair (a path with two edges and two disjoint edges) is the only exception, and for d ≤ 3 there is none. So the paper's example works only for n = 4.
- **How it is proved.** Facet degrees of the vertices and pairs of vertices of the complex, and degrees in its 1-skeleton, recognise the singletons and their complements and recover a matrix that gives the adjacency matrix of the graph, up to a few small cases settled by edge counts and degree sequences.
- **Lean.** Complete for d ≥ 5 (`ColCx.steingrimsson`: isomorphic complexes if and only if isomorphic graphs) and for the d = 4 example (`ColCx.d4_exception`), with the complex defined from the paper's faces. That the d = 4 pair is the only exception is checked by `check.py`.
- **Earlier claims.** None found. Related, not this question: Example 6.9 of Aslam, Erickson and Sazdanovic (arXiv 2612.04527), which goes in the opposite direction. Jonsson, "The topology of the coloring complex" (2005), was read only as an abstract.

### 203. Which facets of the quasi-semimetric cone are adjacent, for every number of points

Folder: [quasi-semimetric-cone-facet-adjacency](quasi-semimetric-cone-facet-adjacency) · [Write-up](quasi-semimetric-cone-facet-adjacency/writeup.md)

- **Question.** M. Deza, M. Dutour and E. Panteleeva, "Small cones of oriented semi-metrics" (Amer. J. Math. Management Sci. 22, 2002; arXiv math/0111145), Conjecture 1: in the quasi-semimetric cone QMET\_n, a triangle facet is adjacent to every facet it does not conflict with; two non-negativity facets NN\_ij and NN\_i'j' are adjacent unless i' = j or j' = i; the ridge graph has diameter 2 and is an induced subgraph of the ridge graph of the oriented multicut cone OMCUT\_n. Checked by computer for n ≤ 7. The adjacency rules first appear as Conjecture 3 of Deza–Panteleeva (European J. Combin. 21, 2000), proved there for n = 3 and 4.
- **Result.** All four parts hold for every n ≥ 3, with the same adjacency rule in QMET\_n and in OMCUT\_n. That every triangle and non-negativity inequality is a facet of OMCUT\_n is not new: OMCUT\_n is the cone over the weak order polytope, and these are facets there by Fiorini–Fishburn (Discrete Math. 275, 2004), after Gurgel's 1992 thesis.
- **How it is proved.** Oriented multicuts on a face span a subspace that sits inside both faces, so one dimension count settles both cones. A pair of facets involves at most 6 points; each of the 60 patterns has exact integer certificates on its own points, and a lifting argument extends them to every n. Non-adjacent pairs force a third facet to be tight, and a common neighbour exists for each of the 12 non-adjacent patterns.
- **Lean.** Complete (`QM.facets`, `QM.adjacency_rule`, `QM.induced_subgraph`, `QM.diameter_two`), for any finite set of n ≥ 3 points, with both cones defined as in the paper. The certificate tables are checked by `decide +kernel`.
- **Earlier claims.** None found for the adjacency rule. M. M. Deza, E. I. Deza and M. Dutour Sikirić (Chebyshevskii Sbornik 2015) and E. Deza's 2019 survey still state it as a conjecture. The facet part for OMCUT\_n is due to Fiorini–Fishburn, as above. Related, no overlap: Eriksson (AIRR ARR-2026-4P6XWJCDFA8PABFZ, 22 December 2026) on extreme rays; Dokuchaev–Mandel–Plakhotnyk (arXiv 2005.05492) on the symmetry group. Not read: the 2016 book by Deza, Deza and Dutour Sikirić, "Generalizations of finite metrics and cuts", and the 2020 survey.

### 204. A cubic graph with no Petersen minor that is not B-factorizable

Folder: [cubic-petersen-minor-free-not-b-factorizable](cubic-petersen-minor-free-not-b-factorizable) · [Write-up](cubic-petersen-minor-free-not-b-factorizable/writeup.md)

- **Question.** K. Kashiwabara, "Scheduling partial round robin tournaments subject to home away pattern sets" (Electron. J. Combin. 16, 2009, R55; arXiv 0809.3682), Section 5: "We do not know whether there exists a cubic graph without a Petersen minor that is not B-factorizable." The paper's only non-B-factorizable cubic example has a Petersen minor.
- **Result.** Yes. The cubic graph on 10 vertices with edges 04, 06, 07, 15, 17, 18, 25, 28, 29, 37, 38, 39, 46, 49, 56 is planar and 3-connected, has no Petersen minor, and is not B-factorizable: for one 3-day home-away table the edges admit a fractional schedule (a double cover by six compatible perfect matchings) but no real one. By an exhaustive LP check, all connected cubic graphs on at most 8 vertices are B-factorizable, so 10 vertices is the smallest order.
- **How it is proved.** A Petersen minor on 10 vertices would have to be the whole graph, which contains a triangle. The double cover is listed explicitly, and a short case analysis shows that no 3-edge-colouring fits the table.
- **Lean.** Complete (`BFact.answer`: cubic, no Petersen minor, not B-factorizable), with B-factorizability defined as in the paper's Definition 4 and minors by branch sets. Planarity is not in Lean, since Mathlib has no planarity, and the proof does not use it. Companion of number 193, which refutes the same paper's Conjecture 21.
- **Earlier claims.** None found. P. Garcia-Milà, "A 26-team counterexample for home-away pattern sets" (Zenodo 25568262, 23 December 2026), refutes Briskorn's conjecture for the complete league on 26 teams; we read its abstract but not its PDF.

### 205. Multi-annular non-crossing permutations are not generated by disc ones under rotations

Folder: [mingo-nica-multiannulus-conjugation](mingo-nica-multiannulus-conjugation) · [Write-up](mingo-nica-multiannulus-conjugation/writeup.md)

- **Question.** J. A. Mingo and A. Nica, "Annular non-crossing permutations and partitions, and second-order asymptotics for random matrices", IMRN 2004 ([arXiv:math/0303312](https://arxiv.org/abs/math/0303312)), Problem 8.5, part 1°: for l ≥ 3 circles of sizes p\_1, …, p\_l, is the set of multi-annular non-crossing permutations the smallest set that contains the disc non-crossing permutations and is invariant under conjugation by the rotations γ\_1, …, γ\_l of the circles? For two circles this is their Theorem 5.1. In Remark 8.6 they expect the inclusion "closure ⊆ multi-annular" to hold and say it is "less clear what to expect" for the other inclusion.
- **Result.** No, for every l ≥ 3 and all sizes. We use the definition the authors expect (their Problem 8.5, 2°, and Remark 8.6): multi-annular non-crossing means equality in their inequality (8.1). The 3-cycle u\_1 → u\_3 → u\_2 → u\_1 through the first points of circles 1, 2, 3 gives equality, but none of its rotation-conjugates is disc non-crossing. The answer stays no if every visiting order of the internal circles is allowed; the smallest case is sizes (2, 1, 1).
- **How it is proved.** The rotations fix each circle, so every conjugate of the 3-cycle is a 3-cycle x → z → y → x with x < y < z, which runs against the cyclic order and so is crossing. Equality in (8.1) is a direct count: the 3-cycle merges three cycles of τ⁻¹γ into one.
- **Lean.** [MingoNica.lean](mingo-nica-multiannulus-conjugation/lean/MingoNica.lean): `MingoNica.problem_8_5_1_fails` gives, for every l ≥ 3 and all sizes p\_i ≥ 1, a τ with equality in (8.1) that is not in the closure (the intersection of all sets containing the disc non-crossing permutations and invariant under every γ\_i), with the paper's visiting order. Standard axioms only. The remark on every visiting order is checked by `scripts/check_all_orders.py` for the sizes listed in the write-up only.
- **Earlier claims.** None found; the authors left this inclusion open. Collins, Mingo, Śniady and Speicher (math/0606431, read in full) describe the connected many-circle sets by equality in (8.1) and count them, with no generation question. Searched: all 58 citers of the paper with an arXiv copy (text-searched), GitHub issues, code and READMEs, DataCite, and indexes of AI-written preprints and results. Not read: the Mingo–Speicher book chapter on second-order freeness, theses of Mingo's students, and a few journal-only citers.

### 206. Two even symmetric dodecics of Goel, Kuhlmann and Reznick: Q₃ is a sum of squares, Q₄ is not

Folder: [even-symmetric-dodecics-q3-q4](even-symmetric-dodecics-q3-q4) · [Write-up](even-symmetric-dodecics-q3-q4/writeup.md)

- **Question.** C. Goel, S. Kuhlmann and B. Reznick, "The analogue of Hilbert's 1888 theorem for even symmetric forms" ([arXiv:1509.07482](https://arxiv.org/abs/1509.07482); J. Pure Appl. Algebra 221 (2017)). With power sums M\_k, the even symmetric dodecic Q\_n = (M₂³ − 5M₂M₄ + 6M₆)(M₂³ − 7M₂M₄ + 12M₆) is psd for every n and not a sum of squares for n ≥ 5 (Theorem 4.4). Remark 4.5 of the arXiv version: "We have been unable to determine whether Q₃ and Q₄ are sos."
- **Result.** Q₃ is a sum of squares; Q₄ is not. So among n ≥ 3, Q\_n is a sum of squares exactly for n = 3, and Q₄ is a further explicit psd quaternary form that is not a sum of squares.
- **How it is proved.** For Q₃: every square must vanish, with zero gradient, at the zeros (±1, ±1, ±1) and must vanish at the sign versions of (1, 1, 0); on that face the Gram matrix splits into four small blocks and is strictly feasible, and an exact LDLᵀ factorisation gives ten rational squares. For Q₄: an S₄-symmetric linear functional on degree-12 forms, given by nine integers, is negative on Q₄ and positive on every square of a sextic, checked by eight positive definite moment matrices.
- **Lean.** [EvenSymmetricDodecics.lean](even-symmetric-dodecics-q3-q4/lean/EvenSymmetricDodecics.lean): `EvenSymDodecic.main` combines `Q3_sos` (an integer identity checked by `ring`) and `Q4_not_sos` (no finite family of arbitrary real polynomials has squares summing to Q₄; the degree reduction, the functional and the eight LDLᵀ certificates, the last by `decide +kernel`). Q\_n is defined from power sums for general n. Standard axioms only. Not in Lean: that Q₄ is psd (the paper's Theorem 4.4) and the numerical remark on the second factor for n = 3.
- **Earlier claims.** None found. All 16 citers with an arXiv copy (of 19) were text-searched, including the authors' later papers on even symmetric forms; Goel's 2014 thesis does not contain the Q\_n family. The remark is quoted from the arXiv version: the journal text could be read only through Section 3 (its introduction still lists (3, 2d) for d ≥ 6 among the undetermined cases), so whether the journal's Remark 4.5 changed was not checked. Also searched: GitHub issues, code and READMEs, DataCite, and indexes of AI-written preprints and results.

### 208. A semidistributive, trim lattice with no SB-labelling

Folder: [semidistributive-trim-lattice-no-sb-labelling](semidistributive-trim-lattice-no-sb-labelling) · [Write-up](semidistributive-trim-lattice-no-sb-labelling/writeup.md)

- **Question.** Hersh and Mészáros (arXiv 1407.5311, JCTA 2017) introduced SB-labellings; a lattice with one has every open interval homotopy equivalent to a ball or a sphere. McConville (*Crosscut-simplicial lattices*, arXiv 1409.6269, Order 2017) proved that every meet-semidistributive lattice is crosscut-simplicial, "though we do not know whether all such lattices admit an SB-labelling". Mühle (arXiv 1407.7507, Electron. J. Combin. 2015, Remark 3.4) asked the same for semidistributive lattices and for trim lattices.
- **Result.** No to all three. The 11 subsets ∅, {0}, {4}, {1,4}, {2,4}, {3,4}, {1,2,4}, {1,3,4}, {2,3,4}, {1,2,3,4}, {0,1,2,3,4} of {0,…,4}, ordered by inclusion (a cube B₃ on a new bottom, an extra atom, and a new top), form a lattice that is meet- and join-semidistributive and trim but has no SB-labelling.
- **How it is proved.** If u is covered by v ≠ w, an SB-labelling allows only the two labels of u ⋖ v and u ⋖ w on the whole interval [u, v ∨ w], so no element there can have three upper covers. Here u = ∅, v = {0}, w = {4} give the whole lattice, and {4} has three upper covers. Semidistributivity and trimness are finite checks.
- **Lean.** [SBCounter.lean](semidistributive-trim-lattice-no-sb-labelling/lean/SBCounter.lean): `SBCounter.answer` (meet- and join-semidistributive; 5 join- and 5 meet-irreducibles; length 5 with a maximal chain of left-modular elements, so trim; and no labelling satisfies Hersh–Mészáros Definition 3.4, with labels of any type). Standard axioms only; the checks use `decide`.
- **Earlier claims.** None found for the questions. McConville's own Figure 3 is the same lattice without the new top element; he uses it to show a crosscut-simplicial lattice can lack an SB-labelling, and notes that it is not meet-semidistributive. The new top restores semidistributivity and trimness. All arXiv papers citing the three sources were text-searched. Not read: Barnard's thesis (2017), McConville's thesis (2015), and the journal versions of McConville and Hersh–Mészáros.

### 209. Every metric space with at most 13 points has a nearest-neighbour representation in 3-space

Folder: [heitzig-nearest-neighbour-3space](heitzig-nearest-neighbour-3space) · [Write-up](heitzig-nearest-neighbour-3space/writeup.md)

- **Question.** J. Heitzig, "Qualitative visualization of distance information" (arXiv math/0201298, 2002). For a finite metric space with distinct distances, a nearest-neighbour representation in E³ is an injective map that keeps every point's nearest neighbour. Conjecture 7: every metric space with at most thirteen points has one. Conjecture 12: every finite metric space maps into the line with order accuracy at least 1/2 (he proved 3/7 − O(1/n)).
- **Result.** Both conjectures are true. For Conjecture 7 the bound 13 is sharp: a 14-point space has no representation. "Injective" is our reading of the paper's definition; without it the question is trivial, and the paper's Proposition 6 and its remark on 15-point spaces need it (see the write-up).
- **How it is proved.** The nearest-neighbour graph is a forest of trees with a root edge (Heitzig's Proposition 5). Every tree with at most 13 vertices has a placement with all edges of length 1 and all other distances above 1 (an explicit rational placement for each of the 1,301 trees on 13 vertices); stretching the edges slightly outward from the root edge makes each parent the strict nearest neighbour. The 14-point example would force 13 directions at pairwise angles above 60°, which the Musin–Tarasov solution of the Tammes problem for 13 points rules out. Conjecture 12 is an easy averaging argument: a random map orders any two distinct pairs correctly with probability 1/2.
- **Lean.** [lean/](heitzig-nearest-neighbour-3space/lean) (Lake project): `Heitzig.conjecture_7` (every metric space with at most 13 points and distinct distances has an injective nearest-neighbour representation in `EuclideanSpace ℝ (Fin 3)`) and `Heitzig.conjecture_12`. Standard axioms only; the tree tables are checked with `decide +kernel`. By hand: the sharpness of 13, which rests on Musin–Tarasov.
- **Earlier claims.** None found; the paper has no recorded citers. Related: King (CCCG 2006) realises every tree of maximum degree at most 10 as a Euclidean minimum spanning tree in 3-space; our placements show in passing that every tree with at most 13 vertices is one. The 1/2 in Conjecture 12 is the usual random baseline for ordering problems.

### 210. The signature-4 triangulation of the 6-cube: the Joswig–Witte system has no real solution for small s

Folder: [joswig-witte-six-cube-nice](joswig-witte-six-cube-nice) · [Write-up](joswig-witte-six-cube-nice/writeup.md)

- **Question.** Joswig and Witte, "Products of foldable triangulations" (Adv. Math. 210, 2007; arXiv math/0508180), Problem prob:C6: to show that the signature-4 triangulation of the 6-cube is "nice", it suffices that the seven polynomials F\_{C6,0,s}, …, F\_{C6,6,s} in x₁, …, x₆ have no common real zero for all small s > 0. "We leave this as an open problem." The authors note that this would settle the case d ≡ 2 mod 4 of their bound for nice triangulations of cubes.
- **Result.** Yes, with the explicit value s₀ = 12⁻³⁵: for 0 < s ≤ s₀ the system has no real solution. By the authors' reduction the triangulation is nice, and their Algebraic Product Theorem then gives nice triangulations of the d-cube with signature at least (2/3)(d/2)! for every d ≡ 2 mod 4 (so Wronski systems with at least that many real solutions).
- **How it is proved.** Three of the equations factor, leaving a smaller system. For each of the 3⁶ sign patterns of a putative solution, the largest positive and negative terms of each vanishing polynomial must be within a factor 12 of each other; taking logarithms gives linear inequalities in (log s, log|x₁|, …). A search tree for each pattern ends in integer certificates (24,181 leaves) whose sums force log s > −35 log 12.
- **Lean.** [lean/](joswig-witte-six-cube-nice/lean) (Lake project): `JW6.joswig_witte_C6`, the problem as posed: there is s₀ > 0 (namely 12⁻³⁵) such that for 0 < s ≤ s₀ the seven polynomials, copied from the paper, have no common real zero. The certificates are checked with `decide +kernel`; the factorisation, the largest-term lemma and the soundness of the checker are proved. Standard axioms only. Not in Lean: "the triangulation is nice" and the bound (2/3)(d/2)!, which follow from the authors' reduction and theorems.
- **Earlier claims.** None found: all citers of the paper, later work on Wronski systems and foldable triangulations (including Casabella's 2026 thesis, partly read), GitHub and DataCite were searched. Unread: the chapter on cubes in N. Witte's thesis "Foldable Triangulations" (TU Darmstadt, 2007), written after the paper's last arXiv version; its introduction states the nice-cube bound only for d ≢ 2 mod 4. Also unread: the typeset journal text.

### 211. Finite additive posets need not be plain or have a rank (Turaev's questions)

Folder: [additive-posets-not-plain-no-rank](additive-posets-not-plain-no-rank) · [Write-up](additive-posets-not-plain-no-rank/writeup.md)

- **Question.** V. Turaev, "Additive posets, CW-complexes, and graphs" (arXiv 1605.07798, European J. Combin. 2018), Section 13: "Are all finite additive posets plain?" (embeddable in an additive powerset 2^I), and "Does every finite additive poset have a rank? Are all finite additive posets having a rank plain? Is every rank of an additive poset induced by an injective morphism into an additive powerset?"
- **Result.** No to the first three. On (ℤ/2)⁴, choosing a top point on each line of a spread of PG(3,2) gives an additive poset P₁ that is not plain and has no rank; three disjoint lines give P₂, which has a rank but is not plain. Yes to the last, for finite posets: the ranks are exactly the nonnegative integer combinations of the order-preserving linear functionals, so each comes from an injective morphism into a powerset. Every additive poset of dimension at most 3 is plain (computer search), so 16 elements is the smallest size. A consequence: P₁ and P₂ are not homology posets of finite CW-complexes, against a sentence in the paper's introduction (its Theorem 10.1 is stated for plain posets and is not affected).
- **How it is proved.** A plain poset needs order-preserving linear functionals separating its order; P₁ has only two, both vanishing at the same point. A Farkas certificate on five rank inequalities rules out a rank. For ranks in general, Fourier inversion over ℤ/2 writes a rank as a combination of indicator functions of linear functionals, and the rank conditions force the coefficients to be nonnegative integers supported on order-preserving ones.
- **Lean.** [AdditivePosets.lean](additive-posets-not-plain-no-rank/lean/AdditivePosets.lean): `AddPoset.answer` (P₁ is an additive poset, not plain, with no rank; P₂ is an additive poset with an explicit rank and is not plain), with Turaev's definitions of additive poset, plain, independence and rank. Standard axioms only. By hand: the characterisation of ranks (last part of the question) and the dimension-3 search.
- **Earlier claims.** None found; the paper has no recorded citers. The journal version's question section was not read.

### 212. The octahedron answers Mandelshtam's questions on pattern-avoiding representations of circle graphs

Folder: [pattern-avoiding-word-representable-six-vertices](pattern-avoiding-word-representable-six-vertices) · [Write-up](pattern-avoiding-word-representable-six-vertices/writeup.md)

- **Question.** Y. Mandelshtam, "On graphs representable by pattern-avoiding words" (arXiv 1608.07614; Discuss. Math. Graph Theory 39, 2019), Section 6: "Is the disjoint union of two complete graphs of size 4 the smallest non-132-representable circle graph?" and, in the arXiv version, "Is the star on 7 vertices the smallest non-123-representable circle graph?" (the published version has a different second question). A graph is 132-representable (123-representable) if, for some labelling of its vertices, a word avoiding the pattern 132 (123) represents it: two vertices are adjacent exactly when they alternate in the word.
- **Result.** No to both. The octahedron K₂,₂,₂ is a circle graph on 6 vertices that is neither 132- nor 123-representable. By computer search, every graph on at most 5 vertices is both, so 6 is the smallest order; on 6 vertices exactly four graphs are not 132-representable (W₅, the triangular prism, K₃,₃, K₂,₂,₂) and exactly four are not 123-representable (W₅, the prism, K₂,₄, K₂,₂,₂). Gao, Kitaev and Zhang (Australas. J. Combin. 69, 2017, arXiv 1602.08965) asked whether W₅ is the only non-132-representable graph on six vertices; their own remark that prisms are not 132-representable already answers that with the triangular prism, and our part there is only the complete list.
- **How it is proved.** A vertex of degree at least 2 occurs at most twice in any pattern-avoiding representant (from Theorem 3.1 of both papers), so it suffices to search words with each letter once or twice. A depth-first search over such words, pruning as soon as the pattern appears, lists all represented graphs. For the octahedron the same search runs inside Lean.
- **Lean.** [OctahedronPatterns.lean](pattern-avoiding-word-representable-six-vertices/lean/OctahedronPatterns.lean): `PatRep.oct_not_132`, `PatRep.oct_not_123` (under every labelling, no 132-avoiding, resp. 123-avoiding, word represents K₂,₂,₂), with the at-most-twice lemma proved for any length-3 pattern and a kernel-checked search (`decide +kernel`) with a soundness proof; `PatRep.oct_circle` (a 2-uniform word represents K₂,₂,₂, so it is a circle graph). Standard axioms only. Computed, not in Lean: the lists of four, the 5-vertex case and the statements about K₃,₃, K₂,₄ and the prism.
- **Earlier claims.** For Gao–Kitaev–Zhang's question, their prism remark (repeated in Kitaev's survey, arXiv 1705.05924). For Mandelshtam's questions, none found: all citers of both papers were checked, those on pattern-avoiding representations read in full text.


### 213. Four questions of Brenti, Reiner and Roichman on alternating subgroups of Coxeter groups have negative answers

Folder: [alternating-subgroup-orders-coxeter](alternating-subgroup-orders-coxeter) · [Write-up](alternating-subgroup-orders-coxeter/writeup.md)

- **Question.** F. Brenti, V. Reiner and Y. Roichman, "Alternating subgroups of Coxeter groups" (J. Combin. Theory Ser. A 115, 2008; arXiv math/0702177), study the even subgroup W⁺ with Bourbaki's generators r_s = s₀s, its length function, palindromes and weak and strong orders. Everything behaves well when s₀ is evenly-laced. For general s₀ they ask: does the set P_L(w) of left palindromic descents determine w (Question 2.5.7)? Does P_L(v) ⊆ P_L(u) imply v ≤ u in the right weak order (2.6.2)? Are the orders graded by length (2.6.3)? Are the weak orders meet semilattices (2.6.4)?
- **Result.** No to all four. In type B₃ with s₀ the end node joined by m = 3 (W⁺ of order 24), two different elements have the same P_L, the inclusion of P_L sets does not give the weak order, all three orders have maximal chains of two lengths (the strong order has a cover that raises the length by 2), and two elements of the left weak order have no meet. In type A₃ with s₀ the middle node (W⁺ ≅ A₄), Questions 2.6.2, 2.6.3 and 2.6.4 already fail. Two solid edges from the top in the paper's Figure 2.2 belong to neither the left weak nor the left strong order; without them the A₃ picture is not graded and has no meets.
- **How it is proved.** Exact enumeration in the two finite groups, realised as permutations and signed permutations: lengths by breadth-first search in the Cayley graph, palindromes as the closure of R ∪ R⁻¹ under x ↦ a x a (agreeing with the paper's Proposition 2.5.3), then the orders and their maximal chains.
- **Lean.** [AlternatingOrders.lean](alternating-subgroup-orders-coxeter/lean/AlternatingOrders.lean): the paper's definitions (word length, odd palindromes, P_L, and each order as the reflexive-transitive closure of the paper's relation); `B3.all_four_B3`; `A3.q262_false_A3`, `A3.q263_false_A3`, `A3.q264_false_A3`; `A3.fig22_edges` for the figure. `A3Cox.coxA3` and `B3Cox.coxB3` prove that the permutation groups used, with their generators, are Coxeter systems of types A₃ and B₃ in Mathlib's sense. Standard axioms only.
- **Earlier claims.** None found. The 19 citing works listed by OpenAlex were screened, and the six closest read in part. The JCTA journal text was not read.

### 214. Twisted identities in a Coxeter group whose graph is a tree need not form a graded poset

Folder: [twisted-identities-tree-not-graded](twisted-identities-tree-not-graded) · [Write-up](twisted-identities-tree-not-graded/writeup.md)

- **Question.** A. Hultman, "Twisted identities in Coxeter groups" (J. Algebraic Combin. 28, 2008; arXiv math/0702192), studies the set ι(θ) = {θ(w⁻¹)w} for an involutive diagram automorphism θ, with the order induced from the Bruhat order. He shows it need not be graded (for Ã₂, whose Coxeter graph is a triangle), conjectures that it is graded for finite W (Conjecture 6.1), and asks in Question 6.2: "Is Br(ι(θ)) graded whenever the Coxeter graph of W is a tree?"
- **Result.** No. For the affine Weyl group C̃₃ (Coxeter graph the path s₀ –4– s₁ –3– s₂ –4– s₃) and the flip sᵢ ↦ s₃₋ᵢ, the element v = s₁s₀s₁s₂s₃s₂s₁s₀s₁s₂s₃s₂ of length 12 is a twisted identity, and the interval [e, v] of Br(ι(θ)) has maximal chains with 5 and with 6 steps. Since Hansson proved Conjecture 6.1 (arXiv 1502.03598), a tree can fail only for infinite W, as here. A table of other trees, up to length 14, is computed only.
- **How it is proved.** Twisted identities have even length, so steps of length 2 are covers. For the one step of length 4 in the short chain, every element strictly between in the Bruhat order of W that is a twisted involution has odd length, so none is a twisted identity. The elements and comparisons were computed with exact integer arithmetic in the reflection representation, and checked by a second, independent program.
- **Lean.** [lean/](twisted-identities-tree-not-graded/lean) (Lake project; `HultA.lean`, `HultB.lean`): `Hult.not_graded`, `Hult.two_chain_lengths`, `Hult.v_eq`. W is Mathlib's Coxeter group presented by the Coxeter matrix of C̃₃, θ is defined by the universal property, and length, reflections, Bruhat order, ι(θ) and gradedness are the standard definitions; the integer representation is used only to tell elements apart and to rule out Bruhat steps, and its faithfulness is not assumed. Standard axioms only.
- **Earlier claims.** None found. Credit to Hansson (arXiv 1502.03598) for the finite case of every tree. Not read: Hansson's 2018 Linköping thesis (abstract only), Abdallah–Hansson–Hultman (2019) and Marberg's 2018 JCTA paper.

### 215. The quotient matrix misses the second eigenvalue of the full-flag Johnson graph FJ(n, n−1)

Folder: [full-flag-johnson-second-eigenvalue](full-flag-johnson-second-eigenvalue) · [Write-up](full-flag-johnson-second-eigenvalue/writeup.md)

- **Question.** X. Huang, Q. Huang and S. M. Cioabă, "The second eigenvalue of some normal Cayley graphs of highly transitive groups" (Electron. J. Combin. 26(2), 2019, P2.44; arXiv 1808.01118), Problem 5.3: "For 3 ≤ r < n, does the quotient matrix given in (5) always contain the second eigenvalue of the Full-Flag graph FJ(n,r) = Cay(S\_n, RP^(r))?" Here RP^(r) is the set of (n − r)-reducible permutations, and the quotient matrix comes from the cosets of a point stabiliser.
- **Result.** No, at r = n − 1. For n = 4, Cay(S₄, RP(3)) is 13-regular on 24 vertices and has the eigenvalue 1 + √2, so its second eigenvalue is at least 1 + √2, while the quotient matrix has eigenvalues 13, −1 and −3 ± √10, so it misses the second eigenvalue. This case is what Lean proves. For n = 5 to 10 the same failure is computed in floating point. For 3 ≤ r ≤ n − 2 the two agree in every case computed (n ≤ 8), and that range stays open.
- **How it is proved.** An explicit eigenvector with entries in ℤ[√2] for 1 + √2, simplicity of the degree by a maximum argument (diameter 2), and the Cayley–Hamilton identity of the 4 × 4 quotient matrix.
- **Lean.** [FullFlagJohnson.lean](full-flag-johnson-second-eigenvalue/lean/FullFlagJohnson.lean) (`FFJ.problem_5_3_fails`): RP(n, r), the Cayley graph and the quotient matrix are defined for general n from the paper's definitions, and the n = 4 statement uses Mathlib's eigenvalues; finite checks by kernel `decide`. Not in Lean: that the second eigenvalue equals 1 + √2 exactly, and n ≥ 5. Standard axioms only.
- **Earlier claims.** None found. Greaves and Zhu (arXiv 2603.10406) prove the r = 2 conjectures of the same paper; neither they nor the other 11 citing works treat Problem 5.3. The journal text was not opened; the problem is quoted from arXiv v2.

### 216. The unique steady state of a phosphorylation cascade can be unstable, and the cascade can oscillate (Feliu–Wiuf's Motif (j))

Folder: [feliu-wiuf-cascade-instability](feliu-wiuf-cascade-instability) · [Write-up](feliu-wiuf-cascade-instability/writeup.md)

- **Question.** E. Feliu and C. Wiuf, "Enzyme-sharing as a cause of multi-stationarity in signalling systems" (J. R. Soc. Interface 9, 2012; arXiv 1101.5799), prove that Motif (j), two one-site modification cycles in a cascade with a phosphatase for each layer, has exactly one positive steady state in each stoichiometric class. On its stability they write: "We have not been able to determine this for Motif (j)", and in the supplement, "by random generation of values, it seems that the steady state is stable, though it remains to be proven." Feliu, Knudsen, Andersen and Wiuf (Bull. Math. Biol. 2012, Remark 2.28) sampled the n-layer cascade for 2 ≤ n ≤ 10 with parameters from 10⁻⁶ to 10⁴, always found stability, and "have been unable to provide a mathematical proof."
- **Result.** The steady state need not be stable. Explicit rational rate constants, all between 2.5·10⁻⁶ and 5010, with totals between 100 and 2300, give a positive steady state whose Jacobian on the stoichiometric class has a pair of eigenvalues with positive real part (about 7.84·10⁻⁶ ± 1.153·10⁻³ i). It is linearly unstable and not Lyapunov stable, although it is the only positive steady state in its compact class. By hand, with an exact certificate: varying one rate constant of this example, a simple Hopf bifurcation occurs at a single parameter value with all rate constants still between 2.5·10⁻⁶ and 5010, so the cascade has nonconstant periodic orbits (sustained oscillations) in a class with only one positive steady state. Also by hand, the instability carries over to cascades with any number n ≥ 2 of layers (adding a layer with a small substrate total).
- **How it is proved.** Exact rational arithmetic: all right-hand sides vanish at the point, the characteristic coefficients on the stoichiometric class are positive, the Hurwitz determinant Δ₃ is positive and Δ₅ is negative, so some eigenvalue has positive real part. The region was located by a Newton-polytope argument on the 4,574,382 terms of Δ₅, which shows why random sampling misses it. For the oscillations, the Hurwitz determinants along the one-parameter family are polynomials in the parameter; Δ₁ to Δ₄ have nonnegative coefficients and Δ₅ has exactly one positive simple root, so Liu's criterion and the Hopf theorem apply. The step to n layers is a perturbation argument on the reduced Jacobian.
- **Lean.** [lean-tame/](feliu-wiuf-cascade-instability/lean-tame) (`CascTame.motif_j_unstable`: the point is a positive steady state of the mass-action system, with the conservation laws and the derivative, and a perturbation in the stoichiometric subspace from which no solution of the linearised system tends to 0; `CascTame.motif_j_not_lyapunov_stable`: there is δ > 0 such that arbitrarily close starting points in the same class leave the δ-ball; `CascTame.motif_j_linear_solution_not_tendsto` in LinSol.lean: such a solution of the linearised system exists for all times). The same two theorems for the second example are in [lean/](feliu-wiuf-cascade-instability/lean) (namespace CascData). Exact rational Lyapunov certificates; standard axioms only. Cited, not in Lean: uniqueness of the steady state (Feliu–Wiuf's theorem) and global existence of solutions. By hand: the periodic orbits and the n-layer theorem.
- **Earlier claims.** None found. Hell and Rendall (Math. Biosci. 2016) prove stability for this cascade only in the Michaelis–Menten limit and write that "it is not clear that stability might not be lost for general values of the parameters"; Ventura, Sepulchre and Merajver (PLoS Comput. Biol. 2008) find negative real parts for a reduced model valid when the phosphatase is scarce, which the examples here do not contradict. Sepulchre, Merajver and Ventura (PLoS ONE 2012) assume, without a stability analysis, that single-phosphorylation cascades have a stable equilibrium, and cite earlier findings that sustained oscillations in signalling cascades "can arise ... only with the concomitant occurence of bistability"; the oscillations here occur without bistability. Whether the periodic orbits are stable rests on a first Lyapunov coefficient computed only numerically.

### 218. Same refined spectra do not make complements cospectral

Folder: [refined-spectrum-complements-not-cospectral](refined-spectrum-complements-not-cospectral) · [Write-up](refined-spectrum-complements-not-cospectral/writeup.md)

- **Question.** S. Hayat, M. Javaid and J. H. Koolen, "Graphs with two main and two plain eigenvalues" (Appl. Anal. Discrete Math. 11, 2017; arXiv 1612.00589), define the refined spectrum of a graph: its main eigenvalues, and its plain eigenvalues with their plain multiplicities p = dim(eigenspace ∩ j^⊥). Question 3.4: "Suppose that the graphs Γ₁ and Γ₂ have the same refined spectra. Are their complements cospectral?" They add: "In general, the answer is probably no."
- **Result.** No, as they expected; a small result. Γ₁ with edges 01, 14, 15, 23, 24, 25, 45 and Γ₂, the cone over K₁ ∪ 2K₂, both connected on 6 vertices, have the same refined spectrum, but their complements have 2 and 4 triangles and different characteristic polynomials. 6 vertices is the smallest size; among connected graphs there are 1, 10 and 97 such classes on 6, 7 and 8 vertices (computed).
- **How it is proved.** An invertible matrix P with A₁P = PA₂ and jᵀP = 2jᵀ maps each eigenspace of A₂ onto that of A₁ and j^⊥ onto j^⊥, so main eigenvalues and plain multiplicities agree. P is not orthogonal, so the main angles, which the complement's spectrum depends on, can differ.
- **Lean.** [RefinedSpectrum.lean](refined-spectrum-complements-not-cospectral/lean/RefinedSpectrum.lean) (`RefSpec.question_3_4_negative`): plain multiplicity, main eigenvalues and "same refined spectra" are defined from the paper for real matrices, the graphs are Mathlib simple graphs, and a general transfer lemma plus kernel `decide` checks give the result. Standard axioms only.
- **Earlier claims.** None found, among the 10 citing works and in GitHub searches. arXiv has only v1; the journal text was not read, so it is not checked that Question 3.4 is still there.

### 219. The hypercube Q₆ is ℤ₂⁶-distance antimagic, completing the classification of hypercubes

Folder: [hypercube-q6-group-distance-antimagic](hypercube-q6-group-distance-antimagic) · [Write-up](hypercube-q6-group-distance-antimagic/writeup.md)

- **Question.** S. Cichacz, D. Froncek, K. Sugeng and S. Zhou, "Group distance magic and antimagic graphs" (Acta Math. Sin. Engl. Ser. 32, 2016; arXiv 1309.7454): a graph on |Γ| vertices is Γ-distance antimagic if some bijection ℓ : V → Γ makes the sums of labels over neighbourhoods pairwise distinct. They prove that Q\_d is ℤ₂^d-distance antimagic for odd d ≥ 3 and for d ≡ 0 (mod 4), note that a yes for Q₆ would settle every d ≡ 2 (mod 4), and ask (Problem 3): "Prove or disprove that Q₆ is ℤ₂⁶-distance antimagic."
- **Result.** Yes; a small result. An explicit labelling of the 64 vertices of Q₆ by ℤ₂⁶ has 64 distinct neighbourhood sums. With the paper's odd and d ≡ 0 (mod 4) cases and its product step, Q\_d is ℤ₂^d-distance antimagic exactly when d ≠ 2 (Q₂ = C₄ fails). Only Q₆ is new.
- **How it is proved.** Affine labellings cannot work for d ≡ 2 (mod 4), since then every sum is the same constant; the labelling was found by simulated annealing and is checked directly.
- **Lean.** [HypercubeAM.lean](hypercube-q6-group-distance-antimagic/lean/HypercubeAM.lean) (`HypercubeAM.classification`: distance antimagic ↔ d ≠ 2, for every d; `HypercubeAM.q6_distance_antimagic`): Q\_d is a Mathlib simple graph on `Fin d → ZMod 2`; the labellings of Q₄ and Q₆ are checked by kernel `decide`, and the odd case, d = 2, the product step and the induction are general proofs. Standard axioms only.
- **Earlier claims.** None found, among the 10 citing works (including Anholcer, Cichacz, Froncek, Simanjuntak and Qiu, Discrete Math. 2021, which still lists the result without d ≡ 2 (mod 4)) and in GitHub searches. Gallian's dynamic survey was not read.

### 220. A 5 × 5 counterexample to the sepr-sequence conjecture for sign patterns, the smallest order

Folder: [sepr-sign-pattern-minimal-counterexample](sepr-sign-pattern-minimal-counterexample) · [Write-up](sepr-sign-pattern-minimal-counterexample/writeup.md)

- **Question.** L. Hogben, J. C.-H. Lin, D. D. Olesky and P. van den Driessche, "The sepr-sets of sign patterns" (Linear Multilinear Algebra 2019; arXiv 1807.04874), Conjecture 3.8: a sign pattern has a unique sepr-sequence if and only if, for each order k, either every k × k principal subpattern has a signed determinant, or t\_k = S\* and there are principal subpatterns with signed determinants +, − and 0. They prove one direction, and the other for n ≤ 4.
- **Earlier refutation.** Y. Shitov, "One more counterexample on sign patterns" (arXiv 1902.00897, 2019), already disproved the conjecture with a 12 × 12 pattern.
- **Result.** A 5 × 5 counterexample, the smallest possible order since the authors proved n ≤ 4. Its sepr-set is the single sequence S\* S\* S\* S\* A−, but condition (2) fails at k = 3: no 3 × 3 principal subpattern has signed determinant −, yet every matrix in the class has a negative 3 × 3 principal minor, because a positive combination of two ambiguous minors is always negative.
- **Lean.** [SeprCounterexample.lean](sepr-sign-pattern-minimal-counterexample/lean/SeprCounterexample.lean) (`conjecture_3_8_fails`, `Q_unique_sepr`, `Q_not_cond2`): sign pattern classes, principal minors, the letters t\_k, the sepr-set and signed determinants are defined from the paper and quantified over all real matrices in the class. Standard axioms only.
- **Earlier claims.** Shitov's 12 × 12 example, credited above; no smaller counterexample was found in GitHub searches or among the 3 citing works. The journal version, where the conjecture is numbered 3.1, was not read.

### 221. Matching and lattice-path determinants of lozenge regions (Cook and Nagel, Question 12.1)

Folder: [lozenge-matching-lattice-path-determinants](lozenge-matching-lattice-path-determinants) · [Write-up](lozenge-matching-lattice-path-determinants/writeup.md)

- **Question.** D. Cook II and U. Nagel, "Enumerations of lozenge tilings, lattice paths, and perfect matchings and the weak Lefschetz property" (arXiv 1305.1314), Question 12.1: for every non-empty balanced subregion T of the triangular region T\_d, is \|det Z(T)\| = \|det N(T)\|? Here Z(T) is the bi-adjacency matrix of the triangles of T (its permanent counts lozenge tilings) and N(T)'s entries count lattice paths in ℤ² between the region's start and end points. The paper proves it for triangular subregions (Theorem 5.17).
- **Result.** As stated, no: a connected 10-triangle region in T\_4 with exactly one lozenge tiling has \|det Z(T)\| = 1 and \|det N(T)\| = 2. The same region contradicts the paper's Theorem 5.9 and the theorem on lattice path signs in Cook and Nagel's "Signed lozenge tilings" (Electron. J. Combin. 2017), both stated for every balanced subregion. With paths counted inside the region's lattice L(T), as the paper intends, the answer is yes, for any finite sets of upward and downward triangles.
- **How it is proved.** The counterexample is a direct computation. For the general theorem, the path counts inside L(T) form the inverse of I − S for the step matrix S, and Jacobi's complementary minor identity turns the needed minor of that inverse into a minor of I − S that equals Z(T) up to signs.
- **Lean.** [Lozenge.lean](lozenge-matching-lattice-path-determinants/lean/Lozenge.lean) (`question_12_1_false`, `theorem_5_9_fails`) and [LozengeGeneral.lean](lozenge-matching-lattice-path-determinants/lean/LozengeGeneral.lean) (`LozengeDet.question_12_1`, with the paper's own lattice paths; `question_12_1_lozenge`, with lozenge steps). Standard axioms only, no `native_decide`. A remark that the two signs of a tiling differ by a constant is by hand and is not part of the claim.
- **Earlier claims.** None found among the six citing works, in GitHub issue, code and README searches, or in indexes of AI-written preprints and results.

### 222. Subdividing one edge can lower, and contracting one edge can raise, the packing chromatic number by any amount

Folder: [packing-chromatic-edge-contraction](packing-chromatic-edge-contraction) · [Write-up](packing-chromatic-edge-contraction/writeup.md)

- **Question.** B. Brešar, S. Klavžar, D. F. Rall and K. Wash, "Packing chromatic number under local changes in a graph" (Discrete Math. 340 (2017); arXiv 1608.05577). Theorem 3.2 bounds the packing chromatic number χρ after contracting an edge by 2χρ(G), and the authors write: "we are not aware of any example of a graph such that after the contraction of its edge the packing chromatic number would increase by more than 2". Theorem 2.3 bounds χρ after subdividing one edge, and their examples lower χρ by only 2.
- **Result.** Both changes are unbounded. For every P ≥ 2, a chain of P + 1 cliques H with an edge xy satisfies χρ(H) − χρ(S\_xy(H)) ≥ the number of divisors i ≥ 3 of P + 2. Contracting a new edge of S\_xy(H) gives back H, so the same graph shows that one contraction can raise χρ by that amount. Taking P + 2 = 2^(M+2) gives a change of at least M + 1. This does not settle Problem 9(i) of the survey by Brešar, Ferme, Klavžar and Rall (2020), which asks whether one subdivision can bring χρ from j down to ⌊j/2⌋ + 1.
- **How it is proved.** An explicit packing colouring of the subdivided graph, and an upper bound on the size of each i-packing of H from a potential function along the chain of cliques. The two colour counts differ by one for each divisor i ≥ 3 of P + 2.
- **Lean.** [PackingContraction.lean](packing-chromatic-edge-contraction/lean/PackingContraction.lean) (`PackC.subdivision_unbounded`, `PackC.contraction_unbounded`, `contractIso`): packing colourings, the packing chromatic number, subdivision and contraction defined from scratch for simple graphs. Standard axioms only.
- **Earlier claims.** None found for changes larger than 2, among the citing works and in GitHub, index and DataCite searches. Related: vinnor/proof-ledger (conjectures/packing-no-all-weak-edges) gives a 37-vertex graph where subdividing any one edge lowers χρ by exactly 2.

### 223. Burgarth's hidden Markov identifiability conjectures: false for the directed cycle, true for the penta-sun

Folder: [hidden-markov-zero-forcing-identifiability](hidden-markov-zero-forcing-identifiability) · [Write-up](hidden-markov-zero-forcing-identifiability/writeup.md)

- **Question.** D. K. Burgarth, "Identifying combinatorially symmetric Hidden Markov Models" (Electron. J. Linear Algebra 34 (2018); arXiv 1709.02932), Section 4: a Markov chain is observed only on a set of states. For the chain on a directed cycle with self-loops, "We conjecture that the minimum number of vertices to be observed is actually S − 1"; for the penta-sun graph H₅, "We conjecture that the corresponding Markov chain can be uniquely identified using nodes {9, 10}."
- **Result.** The directed-cycle conjecture is false for every S ≥ 4: a set identifies every chain if and only if no two consecutive states are hidden, so at least S/2 states are needed and ⌈S/2⌉ suffice. The penta-sun conjecture is true for every chain with the H₅ pattern, not only generic ones. This also answers Burgarth's question whether a chain can be identified from fewer states than the zero forcing number of its graph: yes, since H₅ needs 2 and its zero forcing number is 3.
- **How it is proved.** For the cycle, a two-step path computation for the criterion and an explicit similarity for the counterexamples. For the penta-sun, Burgarth's Lemma 2, first-return kernels and a uniqueness lemma that uses the interlacing of a 2 × 2 block's eigenvalues with its corner entry.
- **Lean.** [BurgarthHMM.lean](hidden-markov-zero-forcing-identifiability/lean/BurgarthHMM.lean) (`HMMCycle.identifies_iff`, `HMMCycle.conjecture_false`, `HMMCycle.card_bound`, `PentaSun.identifiable`): the exact criterion, the refutation for S ≥ 4, the S/2 lower bound and the penta-sun theorem, for row-stochastic chains with the given pattern. The construction reaching ⌈S/2⌉ is by hand. Standard axioms only.
- **Earlier claims.** None found among the five citing works and in GitHub, index and DataCite searches. The published ELA text was not read; the arXiv version was used.

### 224. Evans, Greene and Van Veen's skew-symmetric Toeplitz determinant conjecture: true for every even n

Folder: [skew-toeplitz-band-determinant-conjecture](skew-toeplitz-band-determinant-conjecture) · [Write-up](skew-toeplitz-band-determinant-conjecture/writeup.md)

- **Question.** R. Evans, J. Greene and M. Van Veen, "Nullities for a class of skew-symmetric Toeplitz band matrices" (Linear Algebra Appl. 2020; arXiv 2002.02550). A(n,k,x) is the n × n skew-symmetric Toeplitz matrix with 1 on superdiagonals 1 to k and −x on the others. "When n is even, we conjecture that the zero x = 0 of D(n,k,x) has multiplicity N(n,k)", where D is the determinant and N(n,k) the nullity of A(n,k,0). They proved it for k ≥ (n−2)/2 and checked every even n ≤ 150.
- **Result.** True for every even n and every k.
- **How it is proved.** Writing A(n,k,x) = (1+x)A(n,k,0) − xU, with U the sign matrix, reduces the conjecture to the nondegeneracy of the form vᵀUw on the kernel. The kernel is spanned by consecutive shifts of one vector, its Gram matrix is a skew Toeplitz matrix built from the vector's autocorrelation, and a periodicity argument shows that the autocorrelation is constant at lags 1 to N − 1, which makes the Gram matrix nonsingular.
- **Lean.** [SkewToeplitz.lean](skew-toeplitz-band-determinant-conjecture/lean/SkewToeplitz.lean) (`SkewT.egvv_conjecture`): the order of the zero of the determinant at 0 equals the dimension of the kernel of A(n,k,0), for every even n and 1 ≤ k < n, with the matrix defined entrywise as in the paper. Standard axioms only.
- **Earlier claims.** None found among the three citing works, later arXiv papers on banded Toeplitz determinants, and GitHub, index and DataCite searches.

### 225. Knuth's Hamiltonian whirlpool permutations: a linear recurrence for every number of rows

Folder: [knuth-whirlpool-hamiltonian-count](knuth-whirlpool-hamiltonian-count) · [Write-up](knuth-whirlpool-hamiltonian-count/writeup.md)

- **Question.** D. E. Knuth, "Whirlpool permutations" (2020, revised 6 December 2024), lists among the problems he could not solve: "(a) Enumerate m × n whirlpool permutations for which every pair of consecutive elements is horizontally or vertically adjacent." A whirlpool permutation fills an m × n array with 1, …, mn so that every 2 × 2 block increases cyclically, clockwise or counterclockwise.
- **Result.** For every fixed m, the count H(m,n) satisfies a linear recurrence in n with constant integer coefficients, so its generating function is rational. Exact computation gives H(2,n) = 2n² − 2n + 4 (n ≥ 2) and the generating functions for 3 and 4 rows, which are new to the OEIS. There is no formula in m and n jointly, so (a) is answered only row count by row count.
- **How it is proved.** A Hamiltonian whirlpool is encoded column by column: each column records the time order of its cells and on which side the path spends each gap between visits. Neighbouring columns must pass a finite compatibility test, and the encoding is a bijection, so the counts are the words accepted by a finite automaton.
- **Lean.** [Whirlpool.lean](knuth-whirlpool-hamiltonian-count/lean/Whirlpool.lean) (`card_HW_eq_card_words`, `H_eq_matrix_power`, `H_linear_recurrence`): the bijection with valid words, the transfer-matrix formula and the linear recurrence for every m ≥ 1, with the whirlpool and adjacency conditions defined directly. Standard axioms only. The explicit formulas for 3 and 4 rows come from exact rational computation (Berlekamp–Massey on enough terms), not Lean.
- **Earlier claims.** None found in the OEIS, web and MathOverflow searches, and GitHub, index and DataCite searches. Knuth's December 2024 revision still lists (a) as open.

### 226. Knuth's leaper question: {1,2k}-leaper tours of (2k+1)-row boards need 12k columns

Folder: [knuth-leaper-thin-board-tours](knuth-leaper-thin-board-tours) · [Write-up](knuth-leaper-thin-board-tours/writeup.md)

- **Question.** D. E. Knuth, "Leaper graphs" (Math. Gazette 78 (1994); arXiv math/9411240), final section: "What is the smallest n for which {1, 2k}-leapers can make a Hamiltonian circuit of a (2k+1)×n board? ... for larger values of k it appears likely that the answer is 12k. This conjecture is true, at any rate, when k = 2; also n ≥ 36 is necessary when k = 3." N. Beluhov, "Leaper Tours" (Adv. Comb. 2022), Section 10, restates it as open.
- **Result.** True for every k ≥ 2. Also, any tour with n < 4k(k+1) has n divisible by 4k.
- **How it is proved.** A counting lemma on the components of the short-move graph rules out every n < 12k except 4k and 8k; n = 4k closes a short cycle; n = 8k is excluded by a lemma on the components plus a finite transfer automaton whose reachable sets repeat with period 4. An explicit circuit template, uniform in k, gives the tour at n = 12k.
- **Lean.** [KnuthLeaper](knuth-leaper-thin-board-tours/lean) (`KL.main`): for every k ≥ 2, the leaper graph on Fin n × Fin (2k+1) has a Hamiltonian cycle for n = 12k and none for n < 12k. Standard axioms only. Run `lake exe cache get` and `lake build` in the `lean` folder.
- **Earlier claims.** We found no earlier proof. Bullington, Eroh, Roth and Winters (São Paulo J. Math. Sci. 2022) treat only the {1,4}-leaper (k = 2, already stated by Knuth), per their abstract; full text not read.

### 227. Evans, Greene and Van Veen's nullity conjectures for symmetric Toeplitz band matrices: true for every odd k

Folder: [symmetric-toeplitz-band-odd-k](symmetric-toeplitz-band-odd-k) · [Write-up](symmetric-toeplitz-band-odd-k/writeup.md)

- **Question.** R. Evans, J. Greene and M. Van Veen, "Nullities for a class of 0-1 symmetric Toeplitz band matrices", Electron. J. Linear Algebra 37 (2021), Section 6 ("Conjectures for odd k"). S(n,k) is the n×n symmetric Toeplitz matrix with 1 on the first k super- and subdiagonals and 0 elsewhere, N₀(n,k) its nullity, N(n,k) the nullity of the skew-symmetric analogue, and G(n,k) the digraph of their 2020 paper. Conjecture 6.4: "N0(n, k) = 0 if (but not only if) the digraph G(n, k) has a cycle of even length." Conjecture 6.5: N₀(n,k) ∈ {N(n,k), 0, 1}; if N₀ > 1 then N₀ = N; if N₀ = 1 then n is odd and N₀ ≤ N, with equality if the null space is generated by a skew-symmetric vector.
- **Result.** Both conjectures hold for every odd k and every n ≥ 1. So do Conjectures 6.1 (the graph of N₀ is a chain of isosceles right triangles, as in their Theorem 5.1 for even k), 6.2 (W′₁(k) counts the n in [0, k²+k) with S(n,k) and S(n+k²+k,k) both singular) and 6.6 (the closed forms for W_z(k)); see [extension-6.1-6.2-6.6.md](symmetric-toeplitz-band-odd-k/extension-6.1-6.2-6.6.md). Conjecture 6.3 (W′₁(k)/k² → 0) is open. Companion of result 224 (same authors, skew-symmetric case).
- **How it is proved.** The kernel of S(n,k) becomes a linear system on two polynomials of degree < k, which splits along the cycles of G(n,k) and one path. A rotation lemma shows that all cycles have the same length and the same sign, and parity counts finish both conjectures.
- **Lean.** [SymToeplitz.lean](symmetric-toeplitz-band-odd-k/lean/SymToeplitz.lean) (`SymT.conjecture_6_4`, `SymT.conjecture_6_5`) and [SymToeplitzExt.lean](symmetric-toeplitz-band-odd-k/lean/SymToeplitzExt.lean) (adds `SymT.conjecture_6_1`, `conjecture_6_2`, `conjecture_6_6`, `conjecture_6_6_one`): stated for the paper's matrices S(n,k), A(n,k), their nullities over ℚ and G(n,k) given by its edges; nothing about N(n,k) or G(n,k) is assumed. Standard axioms only.
- **Earlier claims.** We found no earlier proof. The ELA paper has no citers; the authors' later papers are on other topics.

### 228. Knuth's Fibonacci-matchings search trees: the identity is not minimal and problem 2's order is not maximal

Folder: [knuth-fibonacci-matchings-extremes](knuth-fibonacci-matchings-extremes) · [Write-up](knuth-fibonacci-matchings-extremes/writeup.md)

- **Question.** D. E. Knuth, "Asymptotic size of search trees for Fibonacci matchings" (note on his website, 4 Feb 2020, revised 5 Feb 2020), section "Extremes": "Does the permutation in problem 1 minimize the search tree size? Does the permutation in problem 2 maximize it? I leave those questions to the reader." Problem 1's order is the identity; problem 2's is 2 5 … (3m−1) 3 6 … 3m 1 4 … (3m−2). The toy problems come from Diaconis and Kolesnik (arXiv 1907.02333).
- **Result.** No to both, for every n. The minimum over all n! orders is F_{n+3} + 2F_{n+1} + F_{n−1} − n − 3 (n ≥ 2), exactly F_{n−2} below the identity, attained by 1 2 … (n−2) n (n−1). For n = 3m ≥ 9, swapping the entries 1 and 4 in Knuth's problem-2 order raises the size (by exactly 18·U_{m−3}); for m = 2, 86 < 90. The maximum is at least c·βⁿ with β ≈ 1.7924, against Knuth's α ≈ 1.7806 for his order.
- **How it is proved.** Each level of the tree counts the displacement-1 injections of a set; a splitting lemma gives the least count for every level size, and one chain of sets attains all of them at once. For the maximum, a transfer matrix compares the swapped and unswapped level.
- **Lean.** [FibonacciMatchings.lean](knuth-fibonacci-matchings-extremes/lean/FibonacciMatchings.lean) (`knuth_min`, `treeSize_id`, `min_unique`, `knuth_swap_gain`, `knuth_not_max_two`, `knuth_ratio_unbounded`): the tree is defined from the search itself. In Lean: the exact minimum, that 1 … (n−2) n (n−1) and its mirror are the only minimisers (n ≥ 5), the exact gain 18·U_{m−3}, and that the maximum exceeds any constant times Knuth's order for large m (with rational growth rates). By hand only: the exact constants β and α. The true maximum is open.
- **Earlier claims.** We found no earlier proof. The note still leaves both questions to the reader.

### 229. Knuth's 1985 seminar: monotonic squares in base b are infinite exactly when b − 1 has a square factor

Folder: [knuth-monotonic-squares-every-base](knuth-monotonic-squares-every-base) · [Write-up](knuth-monotonic-squares-every-base/writeup.md)

- **Question.** *Stanford's CS204 Problem Seminar 1985* (D. E. Knuth's problem seminar, ed. R. Haddad, report STAN-CS-85-1055), Problem 1, "Monotonic squares": find all n such that the digits of n and n² are both nondecreasing. Base 10 was solved there. For other bases the report states "A base, b, has classes of infinitely many solutions iff b - 1 is divisible by the square of a prime number" and proves only the "if" direction ("A rigorous formal proof looks messy").
- **Result.** True in both directions, for every b ≥ 2. If b − 1 is squarefree, every solution has fewer than (b + 2)·2^{b−1} base-b digits, and a solution n ≥ b never ends in two digits b − 1. The report's second sentence, that only digits d with (b − 1) | d² repeat without bound, stays open.
- **How it is proved.** A monotonic m satisfies digit-sum((b − 1)m + last digit) ≤ b − 1. Applied to n², a long run of a digit u with (b − 1) ∤ u² would force a long run of a nonzero digit in (b − 1)n² + s, which is too large a digit sum. So runs grow at most geometrically in length from the bottom up.
- **Lean.** [MonotonicSquares.lean](knuth-monotonic-squares-every-base/lean/MonotonicSquares.lean) (`MonoSq.monotonic_squares`, `MonoSq.digits_length_lt`): the "iff" with `Nat.digits`, and the length bound with the slightly weaker constant (b + 3)·2^{b−1}. Standard axioms only.
- **Earlier claims.** We found no earlier proof. OEIS A234841 and A028819 cover base 10 only; ITYM 2009 Problem 3 asks a related question in other bases, with no published solutions found.


### 230. Kallipoliti–Mühle Conjecture 3.28: the bounced strip decomposition realizes the m-Tamari lattice

Folder: [m-tamari-bounced-strip-decomposition](m-tamari-bounced-strip-decomposition) · [Write-up](m-tamari-bounced-strip-decomposition/writeup.md)

- **Question.** M. Kallipoliti and H. Mühle, *The m-cover posets and their applications*, Adv. in Appl. Math. 69 (2015), arXiv:1312.2520, Conjecture 3.28: split an m-Dyck path into m Dyck paths by its strip decomposition, then apply the bouncing map (pairwise Tamari meets and joins in a fixed order). The conjecture says the resulting set of m-tuples, under the componentwise rotation order, is isomorphic to the m-Tamari lattice. The authors checked it by computer for n ≤ 5, m ≤ 7 and n = 6, m ≤ 4; an earlier, since withdrawn version (arXiv:1308.4804) proved n ≤ 3.
- **Result.** True for all m and n, and the isomorphism is the map itself. The k-th bracket entry of the i-th component of ζ(p) is ⌈b/m⌉, where b runs through the k-th block of bracket entries of p in increasing order.
- **How it is proved.** In bracket-vector coordinates every strip takes, in each coordinate, one value from the same block of the path, and these values form a family that is closed under coordinatewise min and max. On such vectors the Tamari meet and join are the coordinatewise min and max, so the bouncing map is a selection-sort network acting coordinate by coordinate. The sorted output determines the bracket vector of p, and the m-Tamari order is the componentwise order on bracket vectors.
- **Lean.** [MTamariStrip.lean](m-tamari-bounced-strip-decomposition/lean/MTamariStrip.lean) (`MT.conjecture_3_28`, `MT.zeta_injective`, `MT.tamari_lattice`): from the paper's own definitions (rotation relation (17), strip decomposition, bouncing order (22)), with meet and join any greatest-lower-bound and least-upper-bound functions for the Tamari order. Standard axioms only.
- **Earlier claims.** We found no earlier proof. The case n ≤ 3 is Mühle's; bracket vectors (Huang–Tamari) and the embedding of the m-Tamari lattice into a Tamari lattice (Bousquet-Mélou–Fusy–Préville-Ratelle) are classical ingredients, both reproved in the Lean file.


### 231. Germ order: every finite set of forbidden distances has a winner (Abrams et al. and Propp)

Folder: [germ-order-winner-exists](germ-order-winner-exists) · [Write-up](germ-order-winner-exists/writeup.md)

- **Question.** A. Abrams, H. Landau, Z. Landau, J. Pommersheim, J. Propp, A. Russell, *Germ order for one-dimensional packings*, arXiv:1807.06495 (Online J. Anal. Combin. 2021), Conjecture conj:avoid-uniq: "For every finite set D of positive integers, there exists a winner for D." A set S ⊆ ℕ is D-avoiding if no two elements differ by an element of D, and S beats S′ in germ order if Σ_{n∈S′} qⁿ ≤ Σ_{n∈S} qⁿ for all q close to 1. The same question is Conjecture 3 of J. Propp, *One-Dimensional Packing: Maximality Implies Rationality*, arXiv:1704.08785: there is a unique germ-maximal D-avoiding set and it is rational.
- **Result.** Both conjectures are true, for every finite D. The winner is eventually periodic, with preperiod plus period at most 2^{max D}, and one interval of q works against all competitors at once.
- **How it is proved.** The argument applies D. Blackwell, *Discrete dynamic programming* (Ann. Math. Statist. 1962): a D-avoiding set is a run of a finite deterministic decision process whose states are the last max D bits, and Σ qⁿ is its discounted reward. For each q an optimal stationary rule exists; there are finitely many rules, and the differences of their values are rational functions of q, so one rule is optimal for all q near 1. Propp had already proved that every germ-maximal D-avoiding set is periodic (his Theorem 4, Theorem avoid-rat in 1807.06495), which gives uniqueness once a winner exists; the new step is existence.
- **Lean.** [GermOrderWinner.lean](germ-order-winner-exists/lean/GermOrderWinner.lean) (`Germ.germ_order_winner`, `Germ.winner_exists_periodic`, `Germ.propp_conjecture`): from the paper's definitions of D-avoiding sets, generating functions and germ order. Standard axioms only.
- **Earlier claims.** We found no earlier proof. The key idea is Blackwell's; the claim here is only its application to germ order.

### 237. Alternating projections can be slower than Dykstra's algorithm with the same limit

Folder: [dykstra-vs-alternating-projections](dykstra-vs-alternating-projections) · [Write-up](dykstra-vs-alternating-projections/writeup.md)

- **Question.** H. H. Bauschke, R. S. Burachik, D. B. Herman and C. Y. Kaya, "On Dykstra's algorithm: finite convergence, stalling, and the method of alternating projections" (Optim. Lett. 14 (2020); arXiv 2001.06747), Sec. 5: "If MAP and Dykstra's algorithm yield the same limit, is it true that the convergence of MAP is never slower than Dykstra?"
- **Result.** No. Take the wedge A = {x : −x₁ + 2x₂ ≤ 0, 4x₁ − 3x₂ ≤ 0}, the line B spanned by (−2, −5) and the start (−7/2, 3). Both methods converge to 0, the projection of the start onto A ∩ B, but the MAP error after n cycles is (36/145)(676/725)ⁿ⁻¹ times ‖u‖ and Dykstra's is (36/145)(81/145)ⁿ⁻¹ times ‖u‖.
- **How it is proved.** MAP's iterates on the line always violate the same edge constraint, the one closer to parallel with B; Dykstra's accumulated correction keeps it projecting onto the other edge, and an invariant on the correction holds for every cycle.
- **Lean.** [DykstraMAP.lean](dykstra-vs-alternating-projections/lean/DykstraMAP.lean) (`map_closed`, `dykstra_closed`, `proj_inter`, `main`): exact closed forms for every run of both methods, with projections defined only as nearest points, and the ratio of the errors tends to infinity. Standard axioms only.
- **Earlier claims.** None for two sets. Related: omar7550/ml-optimization-frontiers (GitHub, 7 Dec 2026) gives three-halfspace families where Dykstra beats cyclic MAP by an unbounded factor; those runs use three sets, so they do not answer the question as posed. Rates of polyhedral Dykstra are governed by active faces (Deutsch and Hundal, 1994).

### 238. Moffat, Moursi and Wang's questions on domains of subdifferentials: not every convex set is one

Folder: [subdifferential-domains-convex-sets](subdifferential-domains-convex-sets) · [Write-up](subdifferential-domains-convex-sets/writeup.md)

- **Question.** S. M. Moffat, W. M. Moursi and X. Wang, "Nearly convex sets: fine properties and domains or ranges of subdifferentials of convex functions" (arXiv 1507.07145; Math. Program. 2016), closing questions: (i) is every convex set in ℝⁿ, n ≥ 2, a domain or range of the subdifferential of a proper lsc convex function (or of a maximally monotone operator)? (ii) the same for nearly convex sets. Nam, Thieu and Yen (2023) list them as unsolved.
- **Result.** No to both, for every n ≥ 2. Domains and ranges of maximally monotone operators are F_σ (a standard closed-graph fact), and the open ball plus the points of a boundary circle at irrational angles is convex but not F_σ. For the ball this is the only obstruction: the open ball plus S ⊆ sphere is a subdifferential domain iff S is F_σ. Question (iii) is not a yes/no question and is not treated.
- **Lean.** [SubdiffDomain.lean](subdifferential-domains-convex-sets/lean/SubdiffDomain.lean) (`SubdiffDom.main`, `SubdiffDom.main_subdiff`, `SubdiffDom.ball_characterization`). Standard axioms only.
- **Earlier claims.** We found no earlier answer.

### 239. Knuth's leaper graphs: the diameter on the smallest connected board grows like (2 + |t|/r)·s

Folder: [knuth-leaper-diameter-notes](knuth-leaper-diameter-notes) · [Write-up](knuth-leaper-diameter-notes/writeup.md)

- **Question.** D. E. Knuth, *Leaper graphs*, Math. Gazette 78 (1994), arXiv:math/9411240, closing section: "what is the diameter of the {r, s}-leaper graph on an (r + s)×(2s) board, when the conditions of Theorem 1 are satisfied?"
- **Result.** D(r,s) ≥ (2 + |t|/r)·s − 2r − 2 for every s > r, and D(r,s) ≤ (2 + |t|/r)·s + C·r for s ≥ 2r with an absolute constant C. So D(r,s) = (2 + |t|/r)·s + O(r). For r = 1 the diameter is 3s − 1 by computation.
- **How it is proved.** The lower bound uses a potential argument that counts the s-steps and the forced crossings between the two halves of the board. The upper bound is an explicit routing.
- **Lean.** [lean/](knuth-leaper-diameter-notes/lean) (`KD.walk_lower_bound`, `KD.dist_lower_bound`): the lower bound, for Knuth's own graph. The distance version assumes connectivity (Knuth's Theorem 1, not formalised). The upper bound is by hand, so this counts as "Not complete". Standard axioms only.
- **Earlier claims.** We found no earlier answer.

### 240. The closed epigraph condition does not imply Bertsekas's constraint qualification

Folder: [closed-epigraph-not-bertsekas](closed-epigraph-not-bertsekas) · [Write-up](closed-epigraph-not-bertsekas/writeup.md)

- **Question.** J. M. Borwein, R. S. Burachik, L. Yao, *Conditions for zero duality gap in convex programming*, arXiv:1211.4953 (J. Nonlinear Convex Anal. 2014), closing open question (i): "Does the Closed Epigraph Condition imply Bertsekas Constraint Qualification?"
- **Result.** No. f₁ = Φ\* and f₂ = Ψ\* on ℝ², with Φ(a,b) = 2b + max(e^{−a}, \|b\|) and Ψ(a,b) = b (both for b ≥ −1), satisfy the closed epigraph condition. But ∂₁f₁(0) + ∂₁f₂(0) = ℝ × [−2, 0) is not closed.
- **Lean.** [ClosedEpigraph.lean](closed-epigraph-not-bertsekas/lean/ClosedEpigraph.lean) (`CEC.main`): properness, closed convex epigraphs, the closed epigraph condition, and the failure of closedness of the ε-subdifferential sum at ε = 1. Standard axioms only.
- **Earlier claims.** We found no earlier answer. The other direction (Bertsekas's condition does not imply the closed epigraph condition) is Burachik–Majeed's Example 3.1, quoted in the source.

### 241. Knuth's "Signed skeletons", Problem 5: for embedded 3VPs the smallest nonplanar skeleton has 14 vertices

Folder: [knuth-signed-skeletons-c3](knuth-signed-skeletons-c3) · [Write-up](knuth-signed-skeletons-c3/writeup.md)

- **Question.** D. E. Knuth, *Signed skeletons* (note, 24 April 2020, revised 5 August 2026), Problem 5: "What's the smallest n for which there's a realizable nonplanar graph with n vertices? I believe that the answer is n = 14." He is "willing to bet that C3 is unrealizable", and believes the same of C5 and C7.
- **Result.** For embedded 3VPs (faces meet only along shared edges and vertices), no nonplanar cubic graph on 12 or fewer vertices is a skeleton, so the answer is 14. Under Knuth's definition as written, sizes up to 8 are ruled out (K₃,₃, C5, C7).
- **How it is proved.** K₃,₃ is a short hand proof. For 8 and 10 vertices, hand-proved geometric facts plus an exhaustive check of face-cycle systems. At 12 vertices, 10 six-face torus systems remain, and an exact rational check over every generic arrangement of 6 planes rules them out.
- **Earlier claims.** The 12-vertex step reduces to "an embedded polyhedral torus needs 7 faces". That was claimed first by fransys-code/math-theorems (18 Dec 2026, hand proof), kaoalllex/polyhedrons (about 22 Dec 2026, the same oriented-matroid method) and ahnevskiy/szilassi (27 Dec 2026). Szilassi (2008) states it without proof. The application to Knuth's problem is what we add.

### 242. Shadow Douglas–Rachford: the step-size bound 1/(3L) is sharp

Folder: [shadow-douglas-rachford-step-size-sharp](shadow-douglas-rachford-step-size-sharp) · [Write-up](shadow-douglas-rachford-step-size-sharp/writeup.md)

- **Question.** E. R. Csetnek, Y. Malitsky, M. K. Tam, *Shadow Douglas–Rachford splitting for monotone inclusions*, Appl. Math. Optim. 80 (2019), arXiv:1903.03393. Theorem 3 proves convergence for λ < 1/(3L). Remark 3: "we conjecture that the interval in which λ lies can be extended to λ ∈ (0, 1/(2L))". The concluding section asks for an improvement "or show, by means of a counterexample, that the condition λ < 1/(3L) is optimal."
- **Result.** It is optimal. With A = γJ and B = J on ℝ² ≅ ℂ (J the quarter turn), λ = t³/(2t²+1) and γ = (2t²+1)/t⁴, the iterates x_n = (−it)ⁿ grow like tⁿ for t > 1. At t = 1, that is λ = 1/3, they stay on the unit circle.
- **Lean.** [ShadowDR.lean](shadow-douglas-rachford-step-size-sharp/lean/ShadowDR.lean) (`SDR.conjecture_false` for every λ ∈ (1/3, 1/2) with L = 1; `SDR.endpoint`). Standard axioms only.
- **Earlier claims.** We found no earlier answer. Fan–Qin–Tan (2021) and Roldán (arXiv 2305.17500, Math. Methods Oper. Res. 2024) extend the method. Roldán's Remark 3.6(3) says his condition allows steps up to 2/(5β). That remark is wrong (f(2/5) < 0), and the example above, perturbed by a small cocoercive term, diverges at λβ = 0.38. His Proposition 3.5 and Theorem 3.7 are correct.

### 244. The weak gap condition for discrete low-discrepancy partitions fails: a small certified counterexample

Folder: [low-discrepancy-gap-condition-counterexample](low-discrepancy-gap-condition-counterexample) · [Write-up](low-discrepancy-gap-condition-counterexample/writeup.md)

- **Question.** O. Angel, A. E. Holroyd, J. B. Martin, J. Propp, *Discrete low-discrepancy sequences*, arXiv:0910.1077, last section: can one partition ℕ into sets F_i of densities π(i) so that the gap between the m-th and n-th elements of F_i is within 1 of (n − m)/π(i)? In the strict sense they show it fails; "if 'within 1' is interpreted in the weak sense ... then we do not know of a counterexample."
- **Result.** It fails in the weak sense too: π = (2/11, 4/11, 5/11) has no such partition, and neither does any (a, b, c)/11 with distinct parts. Every vector with at most 5 parts and denominator at most 10 does have one.
- **Earlier work.** The answer already follows from S. Liu and V. Reis, arXiv:2511.18546 (ITCS 2026), Proposition 5. They show by a Gurobi computation that π = (0.01, 0.48, 0.51) admits no assignment of 100 slots with interval discrepancy at most 1. The weak gap condition implies that interval bound on every window past the first elements (two-line argument in the write-up). What we add is a much smaller explicit example, checked in Lean, and the exact classification.
- **How it is proved.** A valid partition would colour {1, …, 11} so that any two positions x < y of colour i, with k positions of colour i in (x, y], satisfy |a_i(y − x) − 11k| ≤ a_i, where (a_i) = (2, 4, 5). No colouring does.
- **Lean.** [GapCounterexample.lean](low-discrepancy-gap-condition-counterexample/lean/GapCounterexample.lean) (`GapLD.no_gap_partition`): there is no partition of the positive integers into the ranges of three strictly increasing sequences that meets the weak gap condition for this π. The finite search is checked by `decide +kernel`. Standard axioms only.

### 246. Mühle's Conjecture 7.1: the interval polynomial of the shuffle lattices

Folder: [shuffle-lattice-interval-polynomial](shuffle-lattice-interval-polynomial) · [Write-up](shuffle-lattice-interval-polynomial/writeup.md)

- **Question.** Mühle, *Hochschild lattices and shuffle lattices* (European J. Combin. 2022, arXiv:2008.13247), Conjecture 7.1: for Greene's shuffle lattice, the interval polynomial $`G_{a,b}(x,y)=\sum_{u\preceq v}x^{\mathrm{rk}(u)}y^{a+b-\mathrm{rk}(v)}`$ satisfies $`G_{n-1,1}(x,y)=(x+y+1)^{n-2}\bigl(x^2+y^2+1+(n+1)(xy+x+y)\bigr)`$ for n > 0.
- **Result.** The conjecture is true. More generally, with w = x + y + 1 and e = xy + x + y, $`G_{k,l}=\sum_j \binom{k}{j}\binom{l}{j} e^j w^{k+l-2j}`$ for all k, l ≥ 0, which refines Greene's count of intervals.
- **How it is proved.** For l = 1, a direct sum over the letters kept, deleted and inserted. For general k and l, each interval is merged into one word, a normal form for commuting deleted and added letters is chosen, and inclusion–exclusion gives the generating function $`1/((1-ws)(1-wt)-e\,st)`$.
- **Lean.** `ShufL.muhle_conjecture_7_1` (n ≥ 2) and `ShufL.muhle_conjecture_7_1_n1` (n = 1) prove Conjecture 7.1 over any commutative ring, for Shuf(n − 1, 1) encoded as the a-letters present and the down-set of a-letters before b, with Greene's order and the paper's rank. The general formula for all k and l is by hand and checked by computer.
- **Earlier claims.** We found no earlier proof. The l = 1 case is a short computation, so it may be folklore. McConville and Mühle's *Bubble Lattices II* (arXiv:2208.13683) proves a formula of the same shape for a different polynomial, the F-triangle of the noncrossing bipartite complex.

### 247. Bollobás, Leader and Walters: an explicit Borel set in the plane where neither player can draw the race to a point

Folder: [lion-man-explicit-no-drawing-space](lion-man-explicit-no-drawing-space) · [Write-up](lion-man-explicit-no-drawing-space/writeup.md)

- **Question.** Bollobás, Leader and Walters, *Lion and man — can both win?* (Israel J. Math. 2012, arXiv 0909.2524), build a space in which neither player has a drawing strategy in the race to a point, using sets A, B ⊂ (0,1) obtained by transfinite recursion. Section 5 asks: "Is there an 'explicit' (constructive) example of a metric space in which, for race to a point, neither player has a drawing strategy? In particular, can this happen for a Borel subset of a Euclidean space?"
- **Result.** Yes to both. A = (0,1) minus the points 1/m and 1/m + 1/(8m²n), and B = (0,1) minus the points 1/m and 1/m − 1/(8m²n), work in their construction with no choice. The space is a G\_δ, hence Borel, subset of the plane. An explicit version of their two-lions-against-one-man space (neither side has a winning strategy) follows too, using an abstract comb instead of the planar space.
- **How it is proved.** The removed sets accumulate from one side only: S from the right, T from the left. A continuous map f with f(0) = 0 sending B into A (or A into B) would carry a one-sided limit point to a limit from the wrong side, which is impossible. The paper's reduction from strategies to such maps goes through with solid sectors in place of spokes.
- **Lean.** `LionMan.neither_player_draws` proves that in the race to the origin on the planar space (Euclidean metric, speed 1, no lookahead) neither player has a drawing strategy, and `LionMan.X_measurable` proves the space is Borel. The two-lions space is by hand and not in Lean.
- **Earlier claims.** We found no earlier answer. The published journal text could not be obtained, so only the arXiv version was read.


### 248. Fang–Mühle–Novelli Conjecture 7.2: cover enumerator of the type-B parabolic Tamari lattices

Folder: [type-b-parabolic-tamari-cover-enumerator](type-b-parabolic-tamari-cover-enumerator) · [Write-up](type-b-parabolic-tamari-cover-enumerator/writeup.md)

- **Question.** Fang, Mühle and Novelli, *Parabolic Tamari lattices in linear type B* (arXiv 2112.13400; Electron. J. Combin. 31 (2024) P1.65), Conjecture 7.2: for α = (t,1,…,1) the cover enumerator c_α(x) equals Σ_k C(n−t,k) C(n+t,k) x^k, so that \|H_α(231)\| = C(2n, n−t).
- **Result.** True for every n ≥ t ≥ 1 (the case t = 0, type-B Narayana numbers, which the paper cites as known, comes out of the same argument).
- **How it is proved.** A generating tree: inserting ±n into an element of H(n−1,t) and tracking (type, label, number of covers) gives the same tree as the lattice paths with n−t E's and n+t N's, counted by EN factors.
- **Lean.** `TB.fang_muhle_novelli_conjecture_7_2` (Lake project, ten files) is stated with the paper's own definitions: Coxeter length, reflections, inversions and cover inversions, H_α as the minimal-length representatives, and H_α(231) by join-pattern avoidance. Lemma 4.2 (covers) and Lemma 5.2 (block-increasing windows) are proved along the way.
- **Earlier claims.** We found no earlier proof.


### 249. Codenotti and Santos: a rational hollow 3-simplex with a lattice vertex and width 25/8

Folder: [hollow-3-simplex-lattice-vertex](hollow-3-simplex-lattice-vertex) · [Write-up](hollow-3-simplex-lattice-vertex/writeup.md)

- **Question.** Codenotti and Santos, *Hollow polytopes of large width* (arXiv 1812.00916; Proc. AMS 148 (2020)), Section 6 of the arXiv version: they need "a rational hollow simplex with the origin as a vertex and of width larger than its dimension, which can be found in dimension four. We do not know whether one exists in dimension three."
- **Result.** Yes: S = conv{0, (−9,−26,4)/8, (9,−13,−3)/8, (16,−14,23)/8} has no integer point in its interior and lattice width exactly 25/8 > 3. With their direct-sum theorem, eight copies of 8S give a hollow lattice 24-simplex of width 25 (by hand; not a record, since Doolittle–Katthän–Nill–Santos have empty lattice 10-simplices of width 11).
- **How it is proved.** A finite exact check: interior integer points lie in a small box (125 points), and any integer functional of width at most 3 lies in a box of 75 vectors.
- **Lean.** `HollowSimplex.main` proves hollowness (topological interior of the convex hull) and that the lattice width, defined as an infimum over all nonzero integer functionals, equals 25/8. The 24-dimensional corollary is not in Lean.
- **Earlier claims.** We found no earlier answer. Codenotti's 2020 thesis was not read.


### 250. Fang–Mühle–Novelli: the type-D Catalan count for TamB(0,1,…,1,2)

Folder: [type-b-parabolic-tamari-type-d-catalan](type-b-parabolic-tamari-type-d-catalan) · [Write-up](type-b-parabolic-tamari-type-d-catalan/writeup.md)

- **Question.** The last sentence of Section 7 of Fang, Mühle and Novelli, *Parabolic Tamari lattices in linear type B* (arXiv 2112.13400): computational evidence suggests that \|H_α(231)\| for α = (0,1,…,1,2) is the type-D Catalan number (3n−2)/n · C(2n−2, n−1). A small companion of result 248.
- **Result.** True for every n ≥ 2.
- **How it is proved.** H_α(231) is the set of elements of the type-B Tamari set B_n with π(n−1) < π(n); the elements of B_n with a descent at n−1 are in bijection with B_(n−1), and \|B_n\| = C(2n,n) is the case t = 0 of result 248.
- **Lean.** `TB.card_PaperD` and `TB.fang_muhle_novelli_type_D_catalan` (Lake project shared with result 248, plus two files) are stated with the paper's own definitions: split pattern (Definition 5.15), regions, J_α and the parabolic quotient.
- **Earlier claims.** We found no earlier proof.


### 251. McConville: generalized SB-labellings, a crosscut-simplicial lattice with none, and meet-semidistributive lattices always have one

Folder: [crosscut-simplicial-lattice-no-sb2prime-labelling](crosscut-simplicial-lattice-no-sb2prime-labelling) · [Write-up](crosscut-simplicial-lattice-no-sb2prime-labelling/writeup.md)

- **Question.** McConville, *Crosscut-simplicial lattices* (arXiv 1409.6269; Order 34, 2017), Section 2, shows that a lattice with a labelling satisfying (SB1) and his weaker (SB2′) is crosscut-simplicial, and writes: "We do not know of a crosscut-simplicial lattice that does not admit this more general version of SB-labelling." His abstract also asks whether all meet-semidistributive lattices admit an SB-labelling.
- **Result.** Two theorems. (1) The 10-element lattice with covers 0̂ ⋖ a, b, c; a ⋖ p, r; b ⋖ p, q; c ⋖ d, e; e ⋖ r, q; p, q, r, d ⋖ 1̂ is crosscut-simplicial and has no (SB1)+(SB2′) labelling; an exhaustive computer search (not in Lean) shows it is the smallest. (2) Every finite meet-semidistributive lattice has an (SB1)+(SB2′) labelling: label x ⋖ y by the largest m with m ∧ y = x. With [result 208](#208-a-semidistributive-trim-lattice-with-no-sb-labelling), a semidistributive lattice with no (SB2) labelling, this settles both relaxations for meet-semidistributive lattices.
- **How it is proved.** (1) Four applications of (SB2′), at the bottom and at c, force two distinct atom labels onto the same edge. (2) Meet-semidistributivity makes {m : m ∧ y = x} closed under joins; both parts of (SB2′) follow from where a chain first passes above each atom.
- **Lean.** `CrosscutSB.answer` (theorem 1) and `CrosscutSB.exists_SB2_labelling` (theorem 2, for any finite meet-semidistributive lattice), with crosscut-simplicial and (SB1)+(SB2′) labellings defined in general. The minimality search is not in Lean.
- **Earlier claims.** We found no earlier answer. The labelling m(x, y) is standard (the κ map of semidistributive lattices; Barnard, Reading); we found no statement that it satisfies (SB2′). The theses of McConville (2015) and Barnard (2017) were not read.


### 252. Zara's experimental observation: the largest ℓ1-segment in S_n is attained at w_n

Folder: [l1-segment-maximal-genocchi](l1-segment-maximal-genocchi) · [Write-up](l1-segment-maximal-genocchi/writeup.md)

- **Question.** C. Zara, *Cardinality of ℓ1-segments and Genocchi numbers* (arXiv 1304.5798, 2013), proves that the segment [id, w_n] = {v : D(id, v) + D(v, w_n) = D(id, w_n)} in S_n, with D the ℓ1 distance, has a Genocchi number of elements, and reports: "Experimental data suggests that the maximal cardinality of a segment [id, u] in S_n is attained for" u = w_n.
- **Result.** True for every n: #[id, u] ≤ #[id, w_n] for all u ∈ S_n. The Genocchi value is Zara's theorem. Uniqueness of the maximiser (w_n, and also w_n⁻¹ for odd n) was only checked by computer for n ≤ 10.
- **How it is proved.** #[id, u] is the permanent of a board of intervals. Uncrossing two strictly nested intervals never lowers the count, so swaps that do not decrease #[id, u] lead from any u to a cyclic shift (or one odd exception), and explicit chains of uncrossings lead from these to w_n.
- **Lean.** `Zara.zara_conjecture` (Lake project, 749 lines) proves the bound for every n, and `Zara.seg_iff` shows that the interval condition used is the paper's segment defined by the ℓ1 distance. The Genocchi value is not formalised; the kernel checks Zara's values for n = 4 and 5.
- **Earlier claims.** We found no earlier proof. Zara's paper has no citing works in OpenAlex.


### 253. Borisov, Dickinson and Hastings: nine distances determine a convex cube

Folder: [cube-nine-distance-measurements](cube-nine-distance-measurements) · [Write-up](cube-nine-distance-measurements/writeup.md)

- **Question.** Borisov, Dickinson and Hastings, *A congruence problem for polyhedra* (arXiv 0811.4197; Amer. Math. Monthly 117, 2010), show that 10 distance measurements determine a cube, and write: "we do not know whether either of the results for the cube (9 measurements, or 10 distance measurements) is best possible."
- **Result.** For the distance half, 10 is not best possible: a convex hexahedron with the cube's combinatorics and |P0P1| = |P0P2| = |P3P7| = |P5P7| = |P6P7| = 1, |P0P3| = |P0P5| = |P0P6| = |P5P6| = √2 is congruent to the unit cube. Convexity cannot be dropped. Whether 8 distances can ever suffice (a computation at the cube found no candidate, which proves nothing), and the 9 mixed measurements, stay open.
- **How it is proved.** In a frame at P7, the distances and three convexity side conditions give inequalities s ≥ 1 + a, s ≥ 1 + b and a quadratic bound that are tight only at the cube; the planarity of five faces then places the remaining vertices.
- **Lean.** `CB.main` proves that all 28 vertex distances equal the cube's (equal distance matrices give congruence, a classical fact not formalised); `CB.cube_ok` checks that the cube meets the hypotheses, and `CB.core` is the stronger form with five planar faces and three side conditions.
- **Earlier claims.** We found no earlier proof.


### 254. Sinkovic: the inertia bound is tight for the Paley graph on 13 vertices

Folder: [paley-13-inertia-bound-tight](paley-13-inertia-bound-tight) · [Write-up](paley-13-inertia-bound-tight/writeup.md)

- **Earlier answer first.** The question was already settled by Sinkovic in the journal version of the paper, *A graph for which the inertia bound is not tight*, J. Algebraic Combin. 47 (2018) 39–50: N. A. Nielsen's master's thesis *The tightness of the inertia bound of graphs* (Aalborg University, 1 June 2018), Example 4.4, reproduces a tight weight matrix for P(13) and credits it to Sinkovic (2018, p. 40). We know the journal text only through that thesis. The arXiv version (1609.02826 v1), which we read first, still asks "Does there exist an optimal weight matrix for Paley 13?"
- **What is here.** A Lean verification with a different explicit matrix: a symmetric integer matrix, zero on the diagonal and nonzero exactly on the 39 edges of P(13), with weights in {±1, ±2, ±3, ±4}, has 10 positive and 3 negative eigenvalues, so min(13 − 10, 13 − 3) = 3 = α(P(13)). Vertex-transitive graphs on 14 to 16 vertices were not checked.
- **How it is checked.** All roots of the characteristic polynomial are real, so Descartes' rule of signs counts them exactly (10 positive, 3 negative, no zero).
- **Lean.** `Paley13.paley13_inertia_tight` states the matrix's support, its eigenvalue counts through Mathlib's `IsHermitian.eigenvalues`, and α = 3. The counts come from 13 sign changes of det(aI − A), each determinant certified by a triangular factorisation checked with `decide +kernel`.
- **Earlier claims. Answered earlier, in the journal version** (above). Elzinga's 2007 thesis is reported to name P(13) as the smallest vertex-transitive graph then left open; we have not read it.


### 255. Athanasiadis and Roichman: an absolute order on cosets that is not graded

Folder: [absolute-order-coset-not-graded](absolute-order-coset-not-graded) · [Write-up](absolute-order-coset-not-graded/writeup.md)

- **Question.** C. A. Athanasiadis and Y. Roichman, *The absolute order of a permutation representation of a Coxeter group* (arXiv 1112.0856; J. Algebraic Combin. 38, 2013), define an absolute order Abs(X) on the cosets X = W/H and ask: "Does there exist a subgroup H of a Coxeter group W for which Abs(X) is not graded?"
- **Result.** Yes. For W = S₅ and H generated by the 5-cycle i ↦ i+1, the coset of the pentagon reflections has absolute length 2 and is maximal, while the coset of i ↦ 2i has absolute length 3, so maximal chains have 3 and 4 elements. Extras, not in Lean: a smaller example in B₃ with H cyclic of order 4 (computed), and the same construction in S_n for every odd n ≥ 5 (hand proof).
- **How it is proved.** Absolute length in S_n is n minus the number of cycles. Multiplying the reversal coset by any transposition lowers its length, so by the triangle inequality nothing lies above it.
- **Lean.** `AbsOrder.not_graded` proves that Abs(X) is not graded for the S₅ example, with the paper's definitions (absolute length as a least word length, the order by y = wx, gradedness as equal sizes of all maximal chains); `AbsOrder.maximal_rank_two` gives the lengths and maximality. The B₃ example and the odd-n family are not in Lean.
- **Earlier claims.** We found no earlier proof.

### 257. Borodin, Diaconis and Fulman's question: the carries kernels have real eigenvalues in every base

Folder: [carries-kernel-real-eigenvalues](carries-kernel-real-eigenvalues) · [Write-up](carries-kernel-real-eigenvalues/writeup.md)

- **Question.** Borodin, Diaconis and Fulman (Bull. AMS 2010, arXiv 0904.3740), Example 3.1: the carries process in base b is determinantal with Toeplitz kernel K(i,j) = k(j − i), Σ k(m) t^m = 1/(1 − (1−t)^b). For b = 2 the kernel is totally positive; for b ≥ 3 "we do not know if their eigenvalues are real."
- **Result.** They are real, and lie in [0, 1), for every base b ≥ 2 and every size n. So the number of carries is a sum of independent Bernoulli variables.
- **How it is proved.** The characteristic polynomial of K_n equals, up to a change of variable, the numerator A_{n+2,b−1} of the b-th Veronese section of 1/(1−q)^{n+2} (identity (★)). These numerators are real-rooted with negative roots: this is Jochemko's Proposition 3.4 (IMRN 2018), which builds on Savage and Visontai.
- **Lean.** `CarryK.carries_kernel_charpoly_splits` and `CarryK.carries_kernel_eigenvalues_real` prove the full statement from the paper's definition of the kernel, including a self-contained proof of the real-rootedness.
- **Earlier claims.** The real-rootedness step is known (Jochemko, arXiv 1602.09139, Prop. 3.4; Savage–Visontai 1208.3831), and the link between carries and the Veronese construction is in Diaconis and Fulman (0902.0179, Section 5.1). Ours is the identity (★), the observation that these pieces answer the question, and the Lean proof. We do not know whether (★) is classical. We found no earlier statement of the answer.

### 259. Bauschke, Bùi and Wang's Open Problem 3.4: monotonicity can be dropped from the characterization of projectors

Folder: [projector-characterization-without-monotonicity](projector-characterization-without-monotonicity) · [Write-up](projector-characterization-without-monotonicity/writeup.md)

- **Question.** Bauschke, Bùi and Wang (J. Approx. Theory 2019, arXiv 1802.02287), Theorem 3.2: T is the projector onto a nonempty closed convex set iff T is monotone, f = ½‖x − Tx‖² is Gâteaux differentiable and ∇f = Id − T. Open Problem 3.4: "We do not know whether the monotonicity of T can be omitted in Theorem 3.2."
- **Result.** It can. In any real Hilbert space, if f is Gâteaux differentiable with ∇f = Id − T, then ‖x − Tx‖ is the distance to Fix T, T is monotone, Fix T is closed and convex, and T is the projector onto it. No continuity of T is assumed.
- **How it is proved.** ‖x − Tx‖ is 1-Lipschitz; Ekeland's variational principle then shows it equals the distance to Fix T. So ½‖·‖² − f is a supremum of affine functions, hence convex with gradient T, which gives monotonicity; a second Ekeland argument gives convexity of Fix T.
- **Lean.** `PBW.projector` and `PBW.nearest_unique` prove the whole statement for any real complete inner-product space, with Ekeland's principle proved in the file.
- **Earlier claims.** We found no earlier answer. The authors' version of January 2019 still lists the problem as open. Unread: the typeset journal version and a 2018 UBC thesis on projection operators.

### 260. Bauschke, Bùi and Wang's problem P1: FISTA's function values always converge to inf h

Folder: [fista-values-converge-without-minimizers](fista-values-converge-without-minimizers) · [Write-up](fista-values-converge-without-minimizers/writeup.md)

- **Question.** Bauschke, Bùi and Wang, *Applying FISTA to optimization problems (with or) without minimizers* (Math. Program. 2020, arXiv 1811.09313), prove liminf h(x_n) = inf h for FISTA under their parameter condition (39) and ask (P1): "In Theorem 5.3, is it true that h(x_n) → inf h?" They answered it when inf h > −∞ and sup n/τ_n < ∞.
- **Result.** Yes, always: h(x_n) → inf h ∈ [−∞, +∞), with no minimizer, no lower bound on h and no growth condition on τ_n.
- **How it is proved.** The energy h(x_n) + ‖x_n − x_{n−1}‖²/(2γ) decreases; if its limit were above inf h, the summed one-step FISTA inequality would force ‖x_n − x_{n−1}‖² to stay bounded away from 0, contradicting Σ ‖x_n − x_{n−1}‖²/τ_n < ∞.
- **Lean.** `FISTA.fista_values`, `FISTA.fista_tendsto_inf` and `FISTA.fista_tendsto_atBot` prove the statement in any real Hilbert space, including the one-step inequality and the energy decrease, with nothing from the source assumed.
- **Earlier claims.** We found no earlier proof. Attouch and Cabot (SIAM J. Optim. 2018), the source of the energy lemma, could not be read here.

### 261. Kandić and Vavpetič's Question 5.8: restriction to an open set need not be order continuous

Folder: [kandic-vavpetic-restriction-order-continuity](kandic-vavpetic-restriction-order-continuity) · [Write-up](kandic-vavpetic-restriction-order-continuity/writeup.md)

- **Question.** Kandić and Vavpetič, *Topological aspects of order in C(X)* (Positivity 2019, arXiv 1612.05410), Question 5.8: "Is there an example of a functionally Hausdorff space X, an open set A in X and a net (f_α) in C(X) such that f_α ↗ f in C(X) but f_α|A ↗ f|A does not hold in C(A)?" They showed this cannot happen in Tychonoff spaces.
- **Result.** Yes. For functionally Hausdorff X, such A and (f_α) exist exactly when some nonempty open subset of X is nowhere dense in the weak topology induced by C(X). An example: ℝ² with the topology generated by the open sets and by subsets of S = {(a, 0) : a irrational}; the net of continuous functions into [0,1] vanishing on S has supremum 1 in C(X), but its restrictions to the open set S are all 0.
- **How it is proved.** The weak topology Y induced by C(X) is completely regular and has the same continuous functions. An upper bound that fails to dominate f on A gives an open set that is nowhere dense in Y, and conversely such a set W gives the net of functions vanishing on W.
- **Lean.** `KV.main` proves the concrete example on ℝ² (functionally Hausdorff, S open, the net directed, supremum 1 in C(X) and C_b(X), supremum 0 of the restrictions), `KV.tS_eq_generateFrom` identifies the topology, and `KVChar.fail_iff` proves the characterization for an arbitrary topological space. Only the Cantor-set variant of the example is by hand.
- **Earlier claims.** We found no earlier answer. The citing papers we read (Bilokopytov; Bilokopytov–Troitsky) assume Tychonoff spaces. The Positivity journal text could not be read.

### 262. Bauschke, Wang and Wylie's Gauss–Seidel iteration for the resolvent average converges

Folder: [gauss-seidel-resolvent-average-converges](gauss-seidel-resolvent-average-converges) · [Write-up](gauss-seidel-resolvent-average-converges/writeup.md)

- **Question.** Bauschke, Wang and Wylie (SIAM J. Optim. 2012, arXiv 1102.1478) propose a Gauss–Seidel variant T = J_m∘R_m∘⋯∘J_1∘R_1 for finding fixed points of averages of resolvents. Remark 4.6 asks, for m ≥ 3: (Q1) is S = Fix T? (Q2) can one give simple conditions for the convergence of the iteration of T when Fix T ≠ ∅? Their introduction says the method "still lacks a rigorous proof of convergence". Bauschke, Sarada and Wang (J. Convex Anal. 2014) settled only the case where every A_k = 0.
- **Result.** (Q1) Fix T = S for every m. (Q2) S ≠ ∅ is enough: the iterates converge to a point of S in finite dimensions (where S ≠ ∅ is also necessary) and weakly in any real Hilbert space.
- **How it is proved.** Each step only rewrites one coordinate with a firmly nonexpansive map of a convex average of the others, so the distance to any point of S in the max-norm over coordinates never increases. Equality cases of Cauchy–Schwarz and strict convexity then show that cluster points lie in S; in infinite dimensions Opial's lemma finishes the proof.
- **Lean.** `GS.main_resolvent` proves Fix T = S and convergence in finite dimensions in the paper's setting (monotone A_k, resolvents given); `GS.fix_iff` and `GS.converges` do the same for any firmly nonexpansive maps. Weak convergence in Hilbert space is by hand.
- **Earlier claims.** We found no earlier proof. Moffat's 2014 UBC thesis on the resolvent average could not be read.

### 264. Nutini et al.'s open problem: the GS-q rule contracts by 1 − µ1/L at every step

Folder: [gauss-southwell-q-rate-mu1](gauss-southwell-q-rate-mu1) · [Write-up](gauss-southwell-q-rate-mu1/writeup.md)

- **Question.** Nutini, Schmidt, Laradji, Friedlander and Koepke, *Coordinate Descent Converges Faster with the Gauss-Southwell Rule Than Random Selection* (ICML 2015, arXiv 1506.00552), prove the rate min{1 − µ/(Ln), 1 − µ1/L + ε_k} for the GS-q rule on f + Σ g_i(x_i). The arXiv version says: "It is an open problem whether the GS-q rule obtains the rate (1 − µ1/L) in general" (the ICML text: "we conjecture that the above bound holds with ε_k = 0").
- **Result.** Yes: with f µ1-strongly convex in the ℓ1 norm and coordinate-wise L-smooth, and every g_i convex (indicators allowed), each GS-q step contracts the gap by 1 − µ1/L, so F(x_k) − F* ≤ (1 − µ1/L)^k (F(x_0) − F*). Earlier results covered only ℓ1 and box constraints with exponent ⌈k/2⌉ (Karimireddy et al. 2019) or modified rules.
- **How it is proved.** The gap is split coordinate by coordinate using concavity of each one-dimensional model with weights x_i chosen by the intermediate value theorem; the missing lower bound on the Bregman term comes from averaging f over random sign vectors, which combines ℓ1 strong convexity with coordinate-wise smoothness.
- **Lean.** `GSQ.gsq_step` (one step, against any feasible comparison point) and `GSQ.gsq_rate` (k steps) are proved in full, including the coordinate descent lemma and the randomised bound.
- **Earlier claims.** We found no earlier proof. Nutini's 2018 thesis, Karimireddy et al. (AISTATS 2019), Nutini–Laradji–Schmidt (1712.08859) and Ramesh et al. (2307.01169) still have the ε_k term or prove weaker forms.

### 266. Borisov, Dickinson and Hastings: six measurements never determine a regular hexagon

Folder: [regular-hexagon-six-measurements](regular-hexagon-six-measurements) · [Write-up](regular-hexagon-six-measurements/writeup.md)

- **Question.** Borisov, Dickinson and Hastings, *A congruence problem for polyhedra* (arXiv 0811.4197; Amer. Math. Monthly 117, 2010), after Theorem 3.11: "it is relatively easy to determine a regular hexagon by 7 measurements, but it is not known if 6 suffice." Measurements are distances, vertex angles and angles between lines through vertices (their Definition 3.1).
- **Result.** Six never suffice: for each of the 3,652,745,460 choices there is a hexagon, even a strictly convex one, with the same six values as the regular hexagon but not congruent to it. For all but 235,969 of the 1,539,513 hard symmetry classes such hexagons exist arbitrarily close to the regular one.
- **How it is proved.** Choices that leave a vertex free, contain no distance, or are independent to first order fail for simple reasons. Each of the 1,539,513 classes of rank-deficient choices gets either a certified solution (Newton–Kantorovich at 40 digits, with a non-congruence gap and a strict-convexity test) or, for 36 classes, an exact family of solutions through the regular hexagon.
- **Lean.** **Not complete (computer-assisted).** Two independent enumerations agree on every count, and an independent checker verifies every certificate. The certificate file (168 MB) is not in the repository; its sha256 and the programs to regenerate and recheck it are in `code/`.
- **Earlier claims.** We found no earlier answer.

### 267. Drusvyatskiy–Ioffe: quadratic growth without subregularity of the subdifferential, for a C¹ semialgebraic function

Folder: [quadratic-growth-without-subregularity](quadratic-growth-without-subregularity) · [Write-up](quadratic-growth-without-subregularity/writeup.md)

- **Question.** Drusvyatskiy and Ioffe, *Quadratic growth and critical point stability of semi-algebraic functions* (arXiv 1309.1446; Math. Program. 153, 2015), Remark 3.4: at a minimizer that need not be isolated, subregularity of ∂f implies quadratic growth, and "we conjecture that the converse holds for semi-algebraic functions."
- **Earlier work.** A semialgebraic counterexample was already in the literature: Josz and Ouyang (arXiv 2602.22553, February 2026) give a nonsmooth, lower-C² function with the same failure, not linked to the conjecture. Liu and Pan (arXiv 1812.00558) have a simpler discontinuous one. For C² semialgebraic functions the conjecture is true (Rebjock and Boumal, arXiv 2303.00096).
- **Result.** It still fails for functions with a continuous gradient: g = y²(y − x²)²/(y² + (y − x²)²) is C¹ and semialgebraic, has quadratic growth at 0 relative to its critical set (the line y = 0 and the parabola y = x²), but |∇g| is of order t·dist on the curve y = x²/2. This closes the gap to the C² case. By hand, ∇g is even locally Lipschitz.
- **How it is proved.** g ≥ min(y², (y − x²)²)/2 gives quadratic growth; along (t, t²/2) the gradients of the two squared distances nearly cancel.
- **Lean.** `QGS.main` proves that g is C¹, its semialgebraic graph description, the critical set, quadratic growth and the failure of subregularity, stated with the gradient (for a C¹ function the subdifferential is the gradient; Mathlib has no limiting subdifferential). The C^{1,1} claim is by hand.
- **Earlier claims.** Credited above. We found no earlier C¹ example.

### 268. Guglielmi, Gürbüzbalaban, Mitchell and Overton: the real stability radius ODE can converge to a static point

Folder: [real-stability-radius-ode-static-point](real-stability-radius-ode-static-point) · [Write-up](real-stability-radius-ode-static-point/writeup.md)

- **Question.** Guglielmi, Gürbüzbalaban, Mitchell and Overton, *Approximating the real structured stability radius with Frobenius norm bounded perturbations* (arXiv 1702.02486; SIAM J. Matrix Anal. Appl. 2017), Section 3.1: "we do not know whether it is possible for the solution of the ODE to converge to a static point if it is not initialized there."
- **Result.** Yes. For a 3 × 3 example with two inputs and one output, the flow (21) on the unit circle converges to a static point E* from every nearby start, while the rightmost eigenvalue stays simple and unique. At E* the real part of λ is 0, while the true maximum on the circle is about 0.30, so a method built on this ODE can stall and underestimate.
- **How it is proved.** E* is a critical point of Re λ in the whole space (that is what Re(uv*) = 0 means) and a strict local maximum along the circle, so the flow, which reduces to θ̇ = k(θ) g'(θ) with k > 0, is attracted to it.
- **Lean.** `GGO.static_point` proves that E* is static, that solutions exist for all t ≥ 0 from every start near E*, and that every such solution keeps a simple, unique rightmost eigenvalue and converges to E*. The eigenvalue is defined through Mathlib's implicit function theorem.
- **Earlier claims.** We found no earlier answer.

## Physics

These are mathematical statements about quantum theory and other models in physics. They say what the theory or model implies, and are not new claims about nature.

### 53. Telling noisy quantum states apart
Folder: [noisy-state-discrimination-tradeoff](noisy-state-discrimination-tradeoff) · [Write-up](noisy-state-discrimination-tradeoff/writeup.md)

- **Question.** Schmid and Spekkens, *Contextual advantage for state discrimination*, Phys. Rev. X 8 (2018) 011015, [arXiv:1706.04588](https://arxiv.org/abs/1706.04588). Two quantum states are to be told apart in a noisy experiment. The authors find a one-qubit experiment whose success rate is given by a formula in the noise and in how easily the two states are confused (their equation 36). They conjecture that no qubit experiment does better.
- **Result.** The conjecture is true, and it holds in every finite dimension, not only for qubits. The possible combinations of success rate, confusability and noise are described exactly, and a qubit already reaches all of them. Infinite-dimensional systems are not covered.
- **How it is proved.** By hand, with an argument of the same type as Tsirelson's proof of the quantum bound for Bell's inequality. A numerical search over about 57,000 models found no violation.
- **Lean.** The full result is checked, with nothing assumed.
- **Earlier claims.** The answer was already known numerically. Tavakoli, Zambrini Cruzeiro, Uola and Abbott, *Bounding and simulating contextual correlations in quantum theory*, PRX Quantum 2 (2021), [arXiv:2010.04751](https://arxiv.org/abs/2010.04751), confirmed the formula by computer to within 10⁻⁵ on a grid of values, and the credit for that is theirs. What is added here is an exact proof for all values. We found no earlier one.

### 54. Probe states for a one-qubit detector
Folder: [qubit-optimal-probe-states](qubit-optimal-probe-states) · [Write-up](qubit-optimal-probe-states/writeup.md)

- **Question.** Xiao, Wang, Dong and Zhang, *Optimal and two-step adaptive quantum detector tomography*, Automatica 141 (2022) 110296, [arXiv:2106.09255](https://arxiv.org/abs/2106.09255), Appendix B. A quantum detector is calibrated by sending it known probe states. The authors conjecture that optimal sets of M one-qubit probe states exist only for M = 4, 6, 8, 12 and 20, the numbers of corners of the five Platonic solids.
- **Result.** The conjecture is false. Optimal sets exist exactly for M = 4 and every M ≥ 6. The smallest number that the conjecture misses is 7.
- **How it is proved.** By hand. Two parallel rings of states on the Bloch sphere give an explicit optimal set, and a short argument rules out M ≤ 3 and M = 5.
- **Lean.** The full result is checked from the paper's definition of optimal probe states, with nothing assumed. This includes the paper's own Theorem 1 for one qubit, which gives the smallest possible values.
- **Earlier claims.** The underlying geometry was known. Optimal sets are the same as spherical 2-designs on the sphere, and Y. Mimura (Graphs and Combinatorics 6 (1990) 369–372) proved that these exist exactly for 4 points and for 6 or more. What is added here is the link that settles the conjecture, a short proof with explicit states, and the Lean check. We found no earlier note that the conjecture fails.

### 55. Correlations in time and Tsirelson's bound
Folder: [temporal-tsirelson-bound](temporal-tsirelson-bound) · [Write-up](temporal-tsirelson-bound/writeup.md)

- **Question.** Le, Pollock, Paterek, Paternostro and Modi, *Divisible quantum dynamics satisfies temporal Tsirelson's bound*, J. Phys. A 50 (2017), [arXiv:1510.04425](https://arxiv.org/abs/1510.04425). Bell's inequality limits correlations between distant measurements to 2 in classical physics, and Tsirelson's bound limits them to 2√2 in quantum theory. The paper studies the same quantity for one system measured at different times, and makes two conjectures for a qubit. First, it is at most 2√2 whenever the evolution does not depend on what was measured. Second, it is at most 2 if the system starts in the maximally mixed state and the middle step of the evolution is entanglement-breaking.
- **Result.** The first conjecture is true, in every finite dimension. The second is false: an explicit qubit example reaches (1 + √10)/2 ≈ 2.081. Numerically the largest value in that setting is about 2.0998, but that is not proved.
- **How it is proved.** By hand. The bound follows from two standard operator inequalities, and the counterexample can be checked line by line.
- **Lean.** The bound for all finite dimensions and the counterexample are checked, with nothing assumed. The value 2.0998 is by script only.
- **Earlier claims.** None found. The paper itself proves special cases of both conjectures. We read its arXiv version, not the journal version.

### 56. Telling qutrit SIC measurements apart
Folder: [qutrit-sics-estimation-fidelity](qutrit-sics-estimation-fidelity) · [Write-up](qutrit-sics-estimation-fidelity/writeup.md)

- **Question.** Zhu, *Quantum measurements in the light of quantum state estimation*, PRX Quantum 3 (2022) 030306, [arXiv:2111.02841](https://arxiv.org/abs/2111.02841), Conjecture 1. A SIC is a highly symmetric quantum measurement. For three-level systems (qutrits) there is a whole one-parameter family of them. Do two of them perform equally well at estimating an unknown state from three copies only when they are the same up to a change of basis?
- **Result.** Yes. There is also a simple formula for how the performance depends on the parameter, and it strictly increases over the range that covers all cases.
- **How it is proved.** By hand. Symmetry reduces the problem to a few explicit eigenvalues. The step from the family to all qutrit SICs uses the published classification of Hughston and Salamon, [arXiv:1410.5862](https://arxiv.org/abs/1410.5862).
- **Lean.** Not complete. The conjecture is checked for the whole one-parameter family with nothing assumed. For all qutrit SICs, Lean takes the Hughston–Salamon classification as a stated hypothesis and does not prove it.
- **Earlier claims.** None found. An open GitHub issue from October 2026 lists the conjecture as a problem to attempt.

### 57. Bound entanglement as a measurement resource
Folder: [ppt-metrology-bound](ppt-metrology-bound) · [Write-up](ppt-metrology-bound/writeup.md)

- **Question.** Pál, Tóth, Bene and Vértesi, *Bound entangled singlet-like states for quantum metrology*, Phys. Rev. Research 3 (2021) 023101, [arXiv:2002.12409](https://arxiv.org/abs/2002.12409), Conjecture 1. Some entangled states cannot be distilled into pure entanglement, but can still make a measurement more precise. Two parties each hold a qubit and a further system of dimension d. How precise can a measurement get with states that have a positive partial transpose (PPT), which include these? The conjecture says that the quantum Fisher information is at most 16√d/(1+√d). Separable states reach 8, and no state exceeds 16.
- **Result (partial).** The conjecture is true for every PPT state with no coherence between the even qubit sector (00, 11) and the odd one (01, 10). For all PPT states we prove a slightly weaker limit, at most 3.5% above the conjectured value. The conjectured value is reached for every d. The exact maximum is still open for PPT states that do have coherence between the two sectors.
- **How it is proved.** By hand. A bound on the Fisher information from any decomposition of the state is combined with an inequality that follows from the positive partial transpose.
- **Lean.** All three statements above are checked, with nothing assumed. The conjecture itself is not proved in full, by hand or in Lean.
- **Earlier claims.** No proof or disproof found, in whole or in part. The states that reach the value are due to the authors, and the version for every d is due to Haobo Ma and Wenlin Zhang on GitHub, who settled a different question from the paper.

### 58. Entanglement in dual-unitary circuits
Folder: [dual-unitary-transfer-matrix](dual-unitary-transfer-matrix) · [Write-up](dual-unitary-transfer-matrix/writeup.md)

- **Question.** Reid and Bertini, *Entanglement barriers in dual-unitary circuits*, Phys. Rev. B 104 (2021) 014301, [arXiv:2103.12794](https://arxiv.org/abs/2103.12794), Appendix B. The late-time entanglement in a class of quantum circuits is governed by high powers of a matrix built from a unitary W, which acts on two systems of dimensions χ and d. The authors conjecture that (i) its norm, meaning its largest singular value, is d² for all W, and (ii) for almost all W, what remains after removing the leading part has norm below d².
- **Result (partial).** As written, part (i) is false: the swap gate is a counterexample. With eigenvalues in place of singular values, part (i) is true for every W. Part (ii) for eigenvalues is proved when χ divides d or χ is a power of d. In those cases this is enough for the paper's use of the conjecture. Part (ii) for eigenvalues is open for all other χ and d.
- **How it is proved.** By hand. Powers of the matrix have the same form as the matrix itself, which bounds every eigenvalue. Part (ii) then follows from one explicit example for each pair of dimensions listed.
- **Lean.** Not complete. Lean checks part (i) for eigenvalues in full: for every W, the largest modulus of an eigenvalue of the paper's matrix is exactly d². It also checks the counterexample to the trace inequality from which the authors hoped to derive part (i). Everything about almost all W, including part (ii), is by hand only.
- **Earlier claims.** None found. We read version 2 on arXiv, which its authors describe as the journal version.

### 59. A layer invisible from both sides
Folder: [two-sided-invisibility](two-sided-invisibility) · [Write-up](two-sided-invisibility/writeup.md)

- **Question.** Mostafazadeh, J. Phys. A 49 (2016) 445302, [arXiv:1605.06292](https://arxiv.org/abs/1605.06292), Conjecture 1. A thin layer with balanced gain and loss can let light through from one side almost as if the layer were not there, while reflecting light from the other side. The paper solves the standard model of such a layer exactly. It conjectures that the Bessel functions J_(ν+1) and J_(1−ν) have no common zeros other than 0 when ν > 0. If so, the layer is exactly invisible from both sides only at a simple list of wavenumbers.
- **Result.** The conjecture is false. The two functions share a zero at ν ≈ 1.1353, x ≈ 5.3068, and there are infinitely many such cases. Each gives a layer that is exactly invisible from both sides at a wavenumber missing from the paper's list. This is a statement about the model, not a proposal for a device.
- **How it is proved.** By hand. As ν grows from 1 to 2, the zeros of one function move up and those of the other move down, so they must cross.
- **Lean.** The common zero, the invisibility from both sides and the failure of the paper's "only if" statement are checked, with nothing assumed. That there are infinitely many common zeros is by hand only.
- **Earlier claims.** None found. It was already known that Bessel functions of other orders can share zeros. We read the paper's arXiv version, not the journal version.

### 60. Exclusive events in quantum logic
Folder: [partial-boolean-algebra-exclusivity](partial-boolean-algebra-exclusivity) · [Write-up](partial-boolean-algebra-exclusivity/writeup.md)

- **Question.** Abramsky and Barbosa, *The logic of contextuality*, CSL 2021, [arXiv:2011.03064](https://arxiv.org/abs/2011.03064), Conjectures 30 and 31. Partial Boolean algebras describe yes/no events that cannot all be measured together. One principle says that events which exclude each other can be measured together. Another says only that the probabilities of such events add up to at most 1. The first implies the second. The authors conjecture that the second also implies the first (30), and a similar converse for single states (31).
- **Result.** Both conjectures are false. The counterexamples have 12 and 30 events. This is about the logical framework, not about nature, since quantum theory satisfies both principles.
- **How it is proved.** By hand, with explicit examples: two three-outcome measurements that refine each other, and five measurements arranged in a cycle.
- **Lean.** Both counterexamples are checked, with nothing assumed. For Conjecture 31, the paper's extended algebra is described by its defining property rather than constructed, and the disproof holds for every algebra with that property.
- **Earlier claims.** No answer to either conjecture found. The 12-event algebra was already known: Liu, Wang, Wang, He and Wang, [arXiv:2506.15071](https://arxiv.org/abs/2506.15071), use it as an example where the first principle fails, but do not discuss the conjectures.

### 67. The output of a hysteresis model
Folder: [preisach-output-distribution](preisach-output-distribution) · [Write-up](preisach-output-distribution/writeup.md)

- **Question.** Schubert and Radons, *Preisach models of hysteresis driven by Markovian input processes*, Phys. Rev. E 96 (2017) 022117, [arXiv:1706.05182](https://arxiv.org/abs/1706.05182), Section III C. The Preisach model describes hysteresis, for example in magnets, as a large collection of two-state switches. The authors drive it with independent random inputs. From simulations they propose a formula for the long-run distribution of the output, and write that they are not able to prove it.
- **Result.** The formula is correct for every value of its parameter, for all symmetric inputs without atoms, and for any starting state. This is a statement about a standard model, not a prediction about a particular material. Inputs with memory, non-symmetric switches and the speed of convergence are not covered.
- **How it is proved.** By hand. Looking backwards in time turns the output into a random stick-breaking process, whose distribution is known. The full proof works with moments.
- **Lean.** The full theorem is checked, with nothing assumed.
- **Earlier claims.** None found. We searched most, but not all, of Schubert's doctoral thesis on the same subject, which treats the formula as an empirical fit.

### 68. Bodies chasing each other on a figure-eight
Folder: [lemniscate-choreographies](lemniscate-choreographies) · [Write-up](lemniscate-choreographies/writeup.md)

- **Question.** Lopez Vieyra and Turbiner, *Superintegrability of (2n+1)-body choreographies, n = 1, 2, 3, …, ∞, on the algebraic lemniscate by Bernoulli*, Int. J. Mod. Phys. A 36 (2021) 2150116, [arXiv:2103.14642](https://arxiv.org/abs/2103.14642). An odd number N of equal bodies follow each other around a figure-eight curve, equally spaced in time. The authors checked numerically up to N = 21 that this solves Newton's equations for a certain force law, and that a list of quantities stays constant. They conjecture both for every odd N.
- **Result.** Both are true for every odd N ≥ 3, and the strength of the repulsive force is given exactly. Most of it also holds for even N. The force law is a mathematical model, not gravity, and nothing is claimed about stability. The paper also expects 8n − 1 independent constants of the motion for N = 2n + 1 bodies. That is not settled here.
- **How it is proved.** By hand, with Jacobi elliptic functions. The positions turn out to be the sides of a closed polygon inscribed in a circle.
- **Lean.** The full result for odd N is checked, with nothing assumed, and so are the statements for even N. A numerical remark on one constant for even N and a remark on large N are not in Lean.
- **Earlier claims.** None found for general N. The cases of three and five bodies are due to Fujiwara, Fukuda and Ozaki (2003) and to Lopez Vieyra ([arXiv:1808.07158](https://arxiv.org/abs/1808.07158)). We did not read the journal version of the 2021 paper.

### 69. An identity in a quantum field theory
Folder: [principal-chiral-identity](principal-chiral-identity) · [Write-up](principal-chiral-identity/writeup.md)

- **Question.** Mariño and Reis, *Renormalons in integrable field theories*, JHEP 04 (2020) 160, [arXiv:1909.12134](https://arxiv.org/abs/1909.12134), Eq. (2.102). In the principal chiral field, a two-dimensional quantum field theory, the free energy can be computed in two independent ways. They agree only if a certain identity between a finite sum and the digamma function holds. The authors checked it for many values of N but had no proof.
- **Result.** The identity holds for every N ≥ 2. This confirms that two published calculations agree. It does not derive either of them, and it makes no new prediction.
- **How it is proved.** By hand. The double sum unfolds into a single sum, which is a case of Gauss' digamma theorem. The result is modest in depth.
- **Lean.** The identity is checked for every N ≥ 2, with nothing assumed, including the case of Gauss' theorem that it needs. The physics that leads to the two calculations is not in Lean.
- **Earlier claims.** None found. The limit of large N was known from Fateev, Kazakov and Wiegmann ([hep-th/9403099](https://arxiv.org/abs/hep-th/9403099)). We did not read the journal version.

### 70. Conserved quantities of relativistic particles
Folder: [ruijsenaars-trace-formulae](ruijsenaars-trace-formulae) · [Write-up](ruijsenaars-trace-formulae/writeup.md)

- **Question.** Arutyunov, Klabbers and Olivucci, *Quantum trace formulae for the integrals of the hyperbolic Ruijsenaars–Schneider model*, JHEP 05 (2019) 069, [arXiv:1902.06755](https://arxiv.org/abs/1902.06755), Eqs. (3.38) and (3.39). The model describes N relativistic particles on a line and can be solved exactly. Classically, its conserved quantities are the traces of powers of one matrix. In quantum theory the entries of that matrix do not commute, and the authors conjectured what replaces these traces: explicit determinant formulas linking two families of quantum traces to the Macdonald operators. They found the formulas by computing small cases.
- **Result.** The formulas hold for every number of particles and every order, for both families. This confirms conjectured formulas for a model. It is not a new prediction about nature. The spin version of the model and the part of the paper with a spectral parameter are not covered.
- **How it is proved.** By hand. The traces themselves are complicated, but certain alternating sums of them have a simple closed form, because all repeated shifts cancel. Partial fractions and induction then give a version of Newton's identities, and the determinant formulas follow because the Macdonald operators commute. That last fact is a known theorem of Ruijsenaars and Macdonald, not a new result.
- **Lean.** The full result is checked, with nothing assumed. This includes our own Lean proof that the Macdonald operators commute.
- **Earlier claims.** None found. We did not read the journal version. A July 2026 paper by two of the same authors and Hardi, [arXiv:2607.28043](https://arxiv.org/abs/2607.28043), uses the determinant formula again without a proof.

### 72. Eigenvectors of products of random matrices
Folder: [ginibre-product-overlap](ginibre-product-overlap) · [Write-up](ginibre-product-overlap/writeup.md)

- **Question.** Burda, Spisak and Vivo, *Eigenvector statistics of the product of Ginibre matrices*, Phys. Rev. E 95, 022134 (2017), [arXiv:1610.09184](https://arxiv.org/abs/1610.09184), Eq. (59). Multiply m random N × N matrices whose entries are independent complex Gaussian numbers. Such products model transfer through many random layers. The eigenvectors of the product are not perpendicular, and a number called the overlap measures by how much. It also controls how strongly small disturbances can move an eigenvalue. From small cases and simulations, the authors conjectured that the mean overlap is 1 + (m/2)(N − 1).
- **Result.** The formula is true for every m ≥ 1 and every N ≥ 1. This is an exact statement about a standard random matrix model, not a new prediction about a particular physical system.
- **How it is proved.** By hand. The matrices are first brought to triangular form, a known step that the paper also starts from. Following all cyclic shifts of the product at once then turns the average into a determinant in a single operator, which has a closed form.
- **Lean.** Not complete. The formula is checked for all m and N, with the average written in the triangular form. The step from the original matrices to that form is a known theorem (Akemann and Burda, 2012) and is not in Lean.
- **Earlier claims.** None found for the general formula. The case m = 1 is due to Chalker and Mehlig, and the paper itself proves N = 2 and the case N = 3, m = 2. We could not go through the full list of papers that cite it.

### 73. Dimers with two empty boundary sites
Folder: [dimer-boundary-monomers](dimer-boundary-monomers) · [Write-up](dimer-boundary-monomers/writeup.md)

- **Question.** Allegra, *Exact solution of the 2d dimer model: Corner free energy, correlation functions and combinatorics*, Nuclear Physics B (2015), [arXiv:1410.4131](https://arxiv.org/abs/1410.4131), Section 5.2. The dimer model counts the ways to cover a lattice with two-site molecules, like dominoes on a board. For a square with even side 2n, the number of coverings is 2ⁿ g² for a whole number g. If two boundary sites are left empty, tables suggested that the new count is always divisible by g, up to powers of 2. Is that true for every even square and every two boundary sites?
- **Result.** Yes. The count with two empty boundary sites is always divisible by 2ⁿ⁻¹ g. This is an exact counting statement about an idealised lattice model. It explains a pattern seen in tables and makes no new prediction about nature.
- **How it is proved.** By hand. The counts are determinants of a signed matrix (Kasteleyn's theorem, a classical result). Writing g as a resultant of two polynomials shows that 2g times the inverse of that matrix has whole-number entries.
- **Lean.** The full conjecture is checked from the definition of the coverings, with nothing assumed. This includes our own Lean proof of Kasteleyn's theorem for these boards, which is classical and not a new result. The extension to more than two empty sites is not in Lean.
- **Earlier claims.** None found.

### 74. Magnets where each spin feels half its neighbours
Folder: [directed-ising-gibbs](directed-ising-gibbs) · [Write-up](directed-ising-gibbs/writeup.md)

- **Question.** Godrèche and Bray, *Nonequilibrium stationary states and phase transitions in directed Ising models*, J. Stat. Mech. (2009) P12016, [arXiv:0911.4011](https://arxiv.org/abs/0911.4011). The Ising model is a standard model of a magnet. In its directed version, each spin reacts to only half of its nearest neighbours, one from each opposite pair. Can the flip rates still be chosen so that the usual equilibrium (Gibbs) distribution stays unchanged in time? The authors found such rates in one and two dimensions, and conjectured that there are none, of any form, on lattices where each site has at least 8 nearest neighbours.
- **Result.** The conjecture is true, in any dimension. More exactly, nonzero rates exist only when each spin feels at most two neighbours, or three in directions of the form a, b and a + b. So they never exist when the chosen directions span three or more dimensions. This holds on periodic lattices with period at least 5, with the same rates at every site. It is a theorem about a model, not a statement about a measured system. Rates that vary from site to site are not covered. Neither is the honeycomb lattice, which Godrèche settled in 2013 ([arXiv:1302.5279](https://arxiv.org/abs/1302.5279)) for rates that are the same in every cell and unchanged when all spins are reversed.
- **How it is proved.** By hand. Comparing the balance equation before and after flipping a few well-chosen spins removes almost every term. What is left forces the rates to be exponential, and then to be zero.
- **Lean.** The full result is checked, including the classification, with nothing assumed.
- **Earlier claims.** None found. The paper itself treats the cubic lattice and rates of exponential form.

### 80. Low moments of a conserved tensor
Folder: [conserved-tensor-moments](conserved-tensor-moments) · [Write-up](conserved-tensor-moments/writeup.md)

- **Question.** Schwartz, *A conjecture about conserved symmetric tensors*, [arXiv:1206.2594](https://arxiv.org/abs/1206.2594) (2012). Take a symmetric tensor field with r indices that is conserved and vanishes quickly at infinity. Multiply it by fewer than r coordinates and integrate over all space. Is the result always zero? The question comes from the gravitational field of a static source.
- **Result.** Yes, for every r and in every dimension. The paper proved special cases, for large enough dimension. This is a small result with a short proof.
- **How it is proved.** By hand. Integration by parts gives linear equations between the integrals, and an induction shows that they have only the zero solution.
- **Lean.** The full statement is checked for tensor fields on ℝⁿ, with nothing assumed.
- **Earlier claims.** None found. The case of two indices is familiar in physics.

### 81. Fluctuations in ensembles of small heat machines
Folder: [ensemble-fluctuation-bound](ensemble-fluctuation-bound) · [Write-up](ensemble-fluctuation-bound/writeup.md)

- **Question.** Gerry, Kalantar and Segal, *Bounds on fluctuations for ensembles of quantum thermal machines*, J. Phys. A 55 (2022) 104005, [arXiv:2109.03526](https://arxiv.org/abs/2109.03526). For several independent refrigerators or engines working between the same heat baths, is the square of the total efficiency always at most the ratio of the total output noise to the total input noise? Numerical simulations suggested so.
- **Result.** No. The bound already fails for pairs of three-level refrigerators, three-level engines and thermoelectric refrigerators, at every operating point. The violations are small, which is why simulations did not show them. If all machines have the same couplings and differ only in their energy gaps, we found no violation, and that version stays open.
- **How it is proved.** By hand. Two machines can be almost equally efficient while one is noisier per unit of current, and that breaks the bound.
- **Lean.** All three cases are checked. The master equation of the machines, the paper's formula for the thermoelectric noise and the standard link between noise and the leading eigenvalue are taken from physics.
- **Earlier claims.** None found. One author's PhD thesis could not be opened, so it was not checked.

### 82. Time spent against the second law
Folder: [violation-fraction-monotonicity](violation-fraction-monotonicity) · [Write-up](violation-fraction-monotonicity/writeup.md)

- **Question.** García-García and Domínguez, *Symmetry for the duration of entropy-consuming intervals*, Phys. Rev. E 89, 052121 (2014), [arXiv:1403.2421](https://arxiv.org/abs/1403.2421). A small driven system can run against the second law for part of the time. The authors link the share of time υ spent this way to a function Φ(υ), and conjecture that Φ quite generally decreases, so that υ = 1/2 is its only zero.
- **Result.** No. The conjecture fails in the paper's own example, a particle dragged by a trap, if the trap is moved quickly forward and then partly back. Whether it holds for steady dragging is open.
- **How it is proved.** By hand. When the trap moves fast the particle hardly moves, and its starting point decides everything. The time spent against the second law and the total entropy then separate.
- **Lean.** The whole argument is checked in continuous time, for any temperature. The formula for the entropy production rate is taken from the paper.
- **Earlier claims.** None found. Lists of citing papers could not be opened.

### 83. Balanced gain and loss
Folder: [pt-symmetric-spectral-singularities](pt-symmetric-spectral-singularities) · [Write-up](pt-symmetric-spectral-singularities/writeup.md)

- **Question.** Ahmed, Kumar and Ghosh, *Three types of discrete energy eigenvalues in complex PT-symmetric scattering potentials*, Phys. Rev. A 98, 042101 (2018), [arXiv:1806.06578](https://arxiv.org/abs/1806.06578). In a PT-symmetric potential, gain on one side is balanced by loss on the other. A spectral singularity is an energy at which such a system acts as a laser at threshold. The authors conjecture that real bound states and spectral singularities exclude each other, and that there is at most one spectral singularity.
- **Result.** Both are false. An explicit smooth potential has a real bound state and a spectral singularity. A potential made of three point interactions has two spectral singularities. A smooth example with two singularities was not found, so the second conjecture stays open for smooth potentials.
- **How it is proved.** By hand. The smooth potential is built backwards from the two solutions that it should have. For point interactions, everything reduces to the zeros of one explicit function.
- **Lean.** All the counterexamples are checked with nothing assumed. That the smooth potential has no other bound state is numerical only.
- **Earlier claims.** None found. Related constructions by Konotop, Zezyulin and others are described in the write-up. Lists of citing papers could not be searched completely.

### 84. Where a random search should restart
Folder: [optimal-resetting-distribution](optimal-resetting-distribution) · [Write-up](optimal-resetting-distribution/writeup.md)

- **Question.** Evans and Majumdar, *Diffusion with optimal resetting*, J. Phys. A 44 (2011) 435001, [arXiv:1107.4225](https://arxiv.org/abs/1107.4225). A searcher diffuses on a line and is sent back at random times to a restart point. Which distribution of restart points finds the target fastest? The authors' formula can become negative. They expected that the true optimum then avoids some regions, but had no proof.
- **Result.** Their expectation is right: the best distribution then leaves an interval empty. There is exactly one best distribution whenever some distribution has a finite search time. For smooth, symmetric, log-concave targets it is given exactly, and it can have point masses at the two ends of an interval.
- **How it is proved.** By hand. The search time is a convex function of the restart distribution, so one inequality characterises the optimum.
- **Lean.** All of this is checked, starting from the paper's formula for the mean search time.
- **Earlier claims.** **The main part was claimed earlier** by Zixuan He, *Optimal physical resetting distributions for arbitrary target laws*, Zenodo [10.5281/zenodo.24701576](https://doi.org/10.5281/zenodo.24701576) (1 December 2026). Zenodo has since removed the record, but the paper is in the author's [GitHub archive](https://github.com/eli3360593302-hue/published-preprints). It has existence, uniqueness and the optimality condition for arbitrary targets, which is more general, and the exact optimum for a Gaussian target. We found it only after our proof was finished. We did not find there the exact optimum for every log-concave target, the general statement about the empty interval, or a Lean proof. The exact optimum for smooth strictly log-concave targets, including asymmetric ones, was also posted earlier in [blakestone-x/math](https://github.com/blakestone-x/math/tree/main/Probability/Evans-Majumdar-Stochastic-Resetting-Logconcave-Optimal-Location-20261225) (25 December 2026), without Lean; our symmetric case is contained in it.

### 85. The majority-vote model on a ring
Folder: [majority-vote-n-site-exact](majority-vote-n-site-exact) · [Write-up](majority-vote-n-site-exact/writeup.md)

- **Question.** Tilles and Fontanari, *Mean-field analysis of the majority-vote model broken-ergodicity steady state*, J. Stat. Mech. (2012), [arXiv:1203.0162](https://arxiv.org/abs/1203.0162). Agents on a ring hold one of two opinions, and change it when both neighbours disagree with them. Is the approximation that follows strings of n neighbouring agents exact for n ≥ 3, as numerical work suggested?
- **Result.** Yes. In the limit of a long ring it gives the exact probabilities of all strings of n neighbours, in the final state and at every earlier time. The three explicit formulas that the paper conjectured are exact.
- **How it is proved.** By hand. Two neighbours that disagree have never changed their opinion, so such a pair cuts the ring into two independent parts.
- **Lean.** The full result is checked, from the master equation on a finite ring to both limits. The match with the paper's own equations is checked for n = 3, and for larger n the equations follow the paper's pattern.
- **Earlier claims.** None found. De Smedt, Godrèche and Luck solved the evenly balanced start in 2002, and the main idea is a known tool for adsorption models. The list of citing papers could not be opened.

### 86. Random walks on networks
Folder: [distinct-sites-lower-bound](distinct-sites-lower-bound) · [Write-up](distinct-sites-lower-bound/writeup.md)

- **Question.** De Bacco, Majumdar and Sollich, *The average number of distinct sites visited by a random walker on random graphs*, J. Phys. A 48, 205004 (2015), [arXiv:1501.01528](https://arxiv.org/abs/1501.01528). Among large random networks with the same average number of links per node, does a random walker find new nodes most slowly on the regular one?
- **Result.** Yes, if the numbers of links of neighbouring nodes are uncorrelated. In general, no. In networks where half the nodes have 3 links and half have 7, and each node has exactly one link to the other kind, exploration is slower than on the regular network, by about 0.2 percent.
- **How it is proved.** By hand. Without correlations the bound follows from Jensen's inequality. For the counterexample, four explicit fractions bound the speed from above.
- **Lean.** Both parts are checked for the paper's formula for the speed. That this formula describes a real walk on a large network is the paper's result and is not proved in Lean. A simulation of 150 million steps agrees with it.
- **Earlier claims.** None found. Lists of citing papers could not be opened.

### 87. A list of conformal field theories
Folder: [three-character-cft-list](three-character-cft-list) · [Write-up](three-character-cft-list/writeup.md)

- **Question.** Hampapura and Mukhi, *Two-dimensional RCFT's without Kac-Moody symmetry*, JHEP 07 (2016) 138, [arXiv:1605.03314](https://arxiv.org/abs/1605.03314). The authors look for candidate theories with three characters and no Kac-Moody symmetry. Testing one integer up to 2,000,000, they found eleven candidates, and wrote: "We suspect (but cannot rigorously prove) that these are all the solutions."
- **Result.** These are all the solutions. If the integer may be negative, there is exactly one more. This is a modest result about the list of candidates. Whether each candidate is a real theory is a separate question.
- **How it is proved.** By hand down to a finite check. The integer condition limits the denominator of one exponent to divisors of 1680, and leaves about 3,200 cases.
- **Lean.** The full classification is checked, starting from the paper's differential equation and rational exponents.
- **Earlier claims.** None found. Later papers classify such theories much further under stronger assumptions.

### 88. Degree growth of lattice KdV reductions
Folder: [kdv-reductions-degree-growth](kdv-reductions-degree-growth) · [Write-up](kdv-reductions-degree-growth/writeup.md)

- **Question.** Van der Kamp, *Growth of degrees of integrable mappings*, J. Difference Equ. Appl. 18 (2012), [arXiv:1005.2065](https://arxiv.org/abs/1005.2065). Periodic reductions of the lattice KdV equation, a standard integrable model, give rational recurrences. Their degrees should grow only quadratically, which is a sign of integrability. The paper conjectures the exact rate of growth, in two forms, and two statements about common factors.
- **Result.** All four are true for every coprime pair of steps except (3, 1), which the paper itself excludes. The degrees are exact, not only upper bounds.
- **How it is proved.** By hand. All the denominators are shown to be different prime polynomials. The degrees and the common factors then follow by counting.
- **Lean.** All four conjectures are checked with nothing assumed, over any field. The paper words one of them informally, and the write-up says how it was read.
- **Earlier claims.** None found, but Hamad's master's thesis (La Trobe, 2013), *Proving polynomial growth of degrees*, could not be read, and some overlap with it cannot be ruled out. Related results are listed in the write-up.

### 89. A repeating singularity in the DTKQ equation
Folder: [dtkq3-period-8-singularity](dtkq3-period-8-singularity) · [Write-up](dtkq3-period-8-singularity/writeup.md)

- **Question.** Hamad and van der Kamp, *From integrable equations to Laurent recurrences*, J. Difference Equ. Appl. 22 (2016), [arXiv:1412.5712](https://arxiv.org/abs/1412.5712), Conjecture 9. In the third-order DTKQ equation, an integrable recurrence, does the order of the zero or pole along u₂ = 0 repeat with period 8?
- **Result.** Yes, for every nonzero parameter and over any field of characteristic zero. The orders are 0, 1, 0, −1, −1, 2, −1, −1, repeated forever. This is a modest result.
- **How it is proved.** By hand. Eight steps bring the recurrence back to the same shape, and a simple linear map shows that this never breaks down.
- **Lean.** The conjecture is checked for the paper's own polynomials, after correcting a misprint in one of its equations.
- **Earlier claims.** None found, but Hamad's PhD thesis, *Laurentification* (La Trobe, 2017), could not be read, and an overlap cannot be ruled out.

### 111. The affine E8 frieze has a quantity of period 2
Folder: [pallister-e8-period-two](pallister-e8-period-two) · [Write-up](pallister-e8-period-two/writeup.md)

- **Question.** Pallister, *Linear relations and integrability for cluster algebras from affine quivers*, Glasgow Math. J. (2021), [arXiv:1909.10306](https://arxiv.org/abs/1909.10306), Conjecture 4.30. The frieze of the affine E8 diagram is a system of nine linked recurrences, studied as a discrete integrable system. Pallister found combinations of its terms that repeat with periods 5 and 3. Does (a(n+30) + a(n)) / a(n+15) repeat with period 2?
- **Result.** Yes, for every solution whose terms are never zero, and as an identity between rational functions of the nine starting values.
- **How it is proved.** By hand from a chain of short identities that a computer search found. The combination a(n) a(n+17) − a(n+2) a(n+15) is written in terms of the quantities of periods 5 and 3, so it has period 15. That is the conjecture in another form.
- **Lean.** The full conjecture is checked with nothing assumed, starting from the paper's recurrences.
- **Earlier claims.** None found. Pallister's PhD thesis (Kent, 2020) also states it as a conjecture. Result 112 is the companion for E7.

### 112. A formula for the affine E7 frieze
Folder: [pallister-e7-conjecture](pallister-e7-conjecture) · [Write-up](pallister-e7-conjecture/writeup.md)

- **Question.** The same paper by Pallister, [arXiv:1909.10306](https://arxiv.org/abs/1909.10306), Conjecture 4.22. In the frieze of the affine E7 diagram, the quantity a(n) h(n+7) − h(n+3) a(n+4) repeats with period 2. Is it always equal to (a(n+12) + a(n)) / h(n+6)?
- **Result.** Yes, for every solution whose terms are never zero, and as an identity between rational functions of the eight starting values.
- **How it is proved.** By hand, with some of the smaller identities found by computer search. A standard relation between three vectors in the plane reduces the formula to one product identity and the known linear relation between terms four steps apart.
- **Lean.** The full conjecture is checked with nothing assumed, together with the period-2 property.
- **Earlier claims.** None found for the formula. The period-2 property is not new: Pallister's PhD thesis (Kent, 2020) proves it. The formula is still a conjecture there.

### 113. Linear relations in a family of discrete Painlevé type
Folder: [hone-inoue-tz-linear-relations](hone-inoue-tz-linear-relations) · [Write-up](hone-inoue-tz-linear-relations/writeup.md)

- **Question.** Hone and Inoue, *Discrete Painlevé equations from Y-systems*, J. Phys. A 47 (2014), [arXiv:1405.5379](https://arxiv.org/abs/1405.5379), Conjecture 5.2. A family of nonlinear recurrences, one for each N ≥ 3, has coefficients that change periodically. Numerical experiments suggested that every solution also satisfies a linear recurrence of order 4(N−1)(N−2) with constant coefficients. The authors verified N = 4 by computer algebra.
- **Result.** True for every N ≥ 3, in exactly the form conjectured for odd and for even N. The constants depend on the solution but not on n. That they are Laurent polynomials in the starting values is not claimed.
- **How it is proved.** By hand. Neighbouring terms satisfy a three-term relation whose coefficient returns to itself after N−1 steps, up to a known factor. After enough steps the factors cancel, and the Cayley–Hamilton theorem gives the linear recurrence.
- **Lean.** The full conjecture is checked with nothing assumed, for every solution that is never zero and for the general solution as rational functions.
- **Earlier claims.** None found.

### 114. Where a recut polygon collapses
Folder: [polygon-recutting-singularity](polygon-recutting-singularity) · [Write-up](polygon-recutting-singularity/writeup.md)

- **Question.** Affolter, de Tilière and Melotti, *The Schwarzian octahedron recurrence (dSKP equation) II: geometric systems*, Discrete Comput. Geom. (2024), [arXiv:2208.00244](https://arxiv.org/abs/2208.00244), Conjecture 7.8. Polygon recutting is an integrable move that reflects each vertex in the perpendicular bisector of its neighbours. If every second vertex starts at one point, the polygon collapses to a point again after a fixed number of steps, as Glick proved. The conjecture gives an explicit formula for that point when the polygon closes after m steps.
- **Result.** For odd m the formula is true as printed. For even m it fails as printed, already for m = 2, where the point is 3 and the formula gives 6/7. Changing one index set and dropping one sign makes it true for every even m, so this may be a misprint.
- **How it is proved.** By hand. Each step is written with 2 × 2 matrices whose product does not depend on the path taken. This gives linear equations for the final point. Cramer's rule solves them, and expanding the determinants gives the sums in the paper.
- **Lean.** The full result is checked with nothing assumed: the paper's sums for odd m, the corrected sums for even m, and the counterexample. Each formula is stated as a product, and as a quotient when the denominator is not zero.
- **Earlier claims.** None found.

### 125. A scattering amplitude formula for all k and n
Folder: [minimal-kinematics-amplitude-formula](minimal-kinematics-amplitude-formula) · [Write-up](minimal-kinematics-amplitude-formula/writeup.md)

- **Question.** Cachazo and Early, *Minimal kinematics: an all k and n peek into Trop⁺G(k,n)*, SIGMA 17 (2021), 078, [arXiv:2003.07958](https://arxiv.org/abs/2003.07958), equation (2.4). Generalized scattering amplitudes for n particles depend on a second number k, with k = 2 the usual case. They are sums over the solutions of the scattering equations, which are hard to solve. On a special family of inputs, the minimal kinematics, the authors showed that there is exactly one solution. They conjectured a short product formula for the amplitude, which they checked up to n = 10.
- **Result.** The formula is true for all k ≥ 2 and n ≥ k + 2, up to an overall sign that depends on a convention and is worked out in the write-up.
- **How it is proved.** By hand. An identity between Lagrange interpolation polynomials makes the matrix of second derivatives factor into simple pieces, and its determinant becomes a product of triangular ones.
- **Lean.** The formula, the determinant behind it and the uniqueness of the solution are checked with nothing assumed. The amplitude is defined by the scattering equations, as in the paper. That it equals a sum over generalized Feynman diagrams for k ≥ 3 is a separate statement, not proved here.
- **Earlier claims.** We found no earlier proof. That the solution is unique is the authors' own result. The closest work is Giménez Umbert and Sturmfels, [arXiv:2501.10805](https://arxiv.org/abs/2501.10805), who evaluate the amplitude for all k and n on a different family of inputs. Two works that cite the paper were not read.

### 126. Planar poles at the minimal kinematics
Folder: [minimal-kinematics-planar-basis](minimal-kinematics-planar-basis) · [Write-up](minimal-kinematics-planar-basis/writeup.md)

- **Question.** The same paper as result 125, Conjecture 9.1. The amplitudes have poles where certain linear functions of the inputs vanish. Early's planar basis lists the basic ones, one for each set J of k labels. What are their values at the minimal kinematics?
- **Result.** The conjecture is true for all n and all k from 1 to n − 1. Each value is a sum of some of the parameters minus a sum of equally many others, and the two sets can be read off from J.
- **How it is proved.** By hand. Each value is written with counting functions, and the coefficient of each parameter is found by elementary counting.
- **Lean.** The full conjecture is checked with nothing assumed, including the statement on the order of the two sets and the value zero for sets of consecutive labels.
- **Earlier claims.** We found no earlier proof. The first step of the proof is not new: it is essentially Theorem 3.10 of Early and Lam, [arXiv:2604.25212](https://arxiv.org/abs/2604.25212).

### 127. A column sum rule for webs of gluons
Folder: [web-mixing-column-sum-rule](web-mixing-column-sum-rule) · [Write-up](web-mixing-column-sum-rule/writeup.md)

- **Question.** Gardi, Smillie and White, *On the renormalization of multiparton webs*, JHEP 09 (2011) 114, [arXiv:1108.1357](https://arxiv.org/abs/1108.1357), equation (5.1). Webs are groups of Feynman diagrams with soft gluons that differ only in the order in which the gluons attach. A web mixing matrix says how they combine. The authors conjectured that every column of this matrix sums to zero when each row is weighted by the number of ways to shrink its diagram to a point, piece by piece.
- **Result.** True for every web with at least two connected pieces, also when identical gluons are not told apart.
- **How it is proved.** By hand, with a short counting argument. The weights form a common left eigenvector of the matrices from which the mixing matrix is built, and an alternating sum of Stirling numbers then vanishes.
- **Lean.** The full conjecture is checked with nothing assumed, starting from the known combinatorial formula for the mixing matrix. That formula is not derived from quantum field theory here.
- **Earlier claims.** We found no earlier proof. Dukes, Gardi, McAslan, Scott and White, [arXiv:1310.3127](https://arxiv.org/abs/1310.3127), proved it for two families of webs. A special case appears in Appendix D.1 of [arXiv:2612.24704](https://arxiv.org/abs/2612.24704). A few theses and articles could not be read in full.

### 130. Dressians of point configurations are too big
Folder: [chirotopal-dressian-dimension](chirotopal-dressian-dimension) · [Write-up](chirotopal-dressian-dimension/writeup.md)

- **Question.** Cachazo, Early and Zhang, *Color-dressed generalized biadjoint scalar amplitudes: local planarity*, SIGMA 20 (2024), 016, [arXiv:2212.11243](https://arxiv.org/abs/2212.11243), Conjecture 13.6. Particle scattering amplitudes of a generalized kind are organised by fans of cones. For n points in the plane in general position, the signs of all the 3 × 3 determinants define one such fan, the chirotopal Dressian. The conjecture makes three claims: the fan has dimension 2(n − 4) throughout, all its vectors come from actual linear spaces, and each largest cone of the tropical Grassmannian lies in no such fan or in a fixed number of them.
- **Result.** The first two claims are false for every n ≥ 11. For a suitable choice of points the fan contains a cone of dimension at least (n − 1)(n − 2)/6, which is more than 2(n − 4). The third claim stays open, and so do n = 9 and 10.
- **How it is proved.** By hand. Start from points on a cubic curve with many collinear triples and move them slightly, so that no three are collinear. Each of the former collinear triples then gives its own direction in the fan. There are too many of them for the claimed dimension and for all vectors to come from linear spaces.
- **Lean.** Both counterexamples, for every n ≥ 11, are checked with nothing assumed, from the paper's definitions.
- **Earlier claims.** None found. Antolini and Early, [arXiv:2411.07293](https://arxiv.org/abs/2411.07293), proved the second claim for n = 6, 7 and 8 and left the general case open. That the full Dressian has dimension of order n² was already known.

### 131. Quiver A-polynomials are tempered
Folder: [quiver-a-polynomials-tempered](quiver-a-polynomials-tempered) · [Write-up](quiver-a-polynomials-tempered/writeup.md)

- **Question.** Noshchenko, *Combinatorics of Nahm sums, quiver resultants and the K-theoretic condition*, JHEP 03 (2021) 236, [arXiv:2007.15398](https://arxiv.org/abs/2007.15398), Conjecture 4.1. A symmetric matrix of integers (a quiver) gives a plane curve, its quiver A-polynomial. Such curves occur in knot theory and topological strings. The curve is called tempered if the polynomials along the edges of its Newton polygon have only roots of unity as roots, which is a condition for it to be quantizable. Is every quiver A-polynomial tempered?
- **Result.** Yes, for every symmetric integer matrix of any size, when the parameters λᵢ by which the variables are scaled are roots of unity, in particular when all λᵢ = 1. For arbitrary λᵢ it already fails for one vertex.
- **How it is proved.** By hand, with a known mechanism. For a symmetric matrix certain symbols attached to the solutions cancel in pairs, and this controls what happens at the ends of the curve.
- **Lean.** The full conjecture is checked with nothing assumed, including that the quiver resultant exists and is unique up to sign.
- **Earlier claims.** We found no earlier proof. Noshchenko proved the case of two vertices and the case of a multiple of the identity matrix. The cancellation is due to Nahm and is used for related varieties by Dimofte, Gabella and Goncharov, by Schrader, Shen and Zaslow, and by others named in the write-up.

### 132. How long a black hole horizon takes to form
Folder: [horizon-formation-time-closed-collapse](horizon-formation-time-closed-collapse) · [Write-up](horizon-formation-time-closed-collapse/writeup.md)

- **Question.** Khodabakhshi, Lü and Shojai, *Gravitational collapse: generalizing Oppenheimer–Snyder and a conjecture on horizon formation time*, Phys. Rev. D 112, 124057 (2025), [arXiv:2506.03702](https://arxiv.org/abs/2506.03702), equation (90). A uniform star collapses to a black hole. Take the time, measured on the surface of the star, from the birth of the horizon at the centre until the surface crosses it. Among all black holes of the same mass, is this time longest for the Schwarzschild black hole? This entry is about a star with a closed interior, released from rest.
- **Result.** No, and no other constant works either. For a given mass the time can be as long as one likes, even when all the usual energy conditions hold. If black holes with the same starting radius are compared, Schwarzschild does have the longest time.
- **How it is proved.** By hand, with an explicit family of black holes for which the time can be written down. The corrected statement follows by comparing two averages.
- **Lean.** The counterexamples, with their energy conditions, and the corrected statement are checked with nothing assumed. The formulas for the time are taken from the paper and not derived from Einstein's equations in Lean.
- **Earlier claims.** None found for the closed case. The flat case of the conjecture is true and was proved by Li, Khodabakhshi and Lü, [arXiv:2512.24421](https://arxiv.org/abs/2512.24421).

### 133. Hair outside a black hole's light ring
Folder: [hairy-black-hole-mass-photonsphere](hairy-black-hole-mass-photonsphere) · [Write-up](hairy-black-hole-mass-photonsphere/writeup.md)

- **Question.** Hod, *Hairy black holes and null circular geodesics*, Phys. Rev. D 84, 124030 (2011), [arXiv:1112.3286](https://arxiv.org/abs/1112.3286), equation (31). Matter that stays outside a black hole is called its hair. Does at least half of the mass of the hair always lie beyond the circular orbit of light?
- **Result.** Not under the paper's general assumptions. There are black holes that meet all of them and have as small a share of the hair's mass beyond the light orbit as one likes. The matter is given by its density and pressures, not by a named field theory, so the bound may still hold in particular theories.
- **How it is proved.** By hand. A thin shell of mass D just inside the light orbit creates a pressure of order D² only, so matter with a mass of order D² is enough outside it.
- **Lean.** The whole statement is checked with nothing assumed, from the paper's equations and conditions. The field equations are taken in the form printed in the paper.
- **Earlier claims.** The idea that the conjecture is false is not ours. The public idea list [andrew-scorchsoft/physics, entry T06-27](https://github.com/andrew-scorchsoft/physics/blob/main/explorations/thousand-directions/territories/T06.md#t06-27) already names it as a claim to test, without a proof and with matter that breaks one of the paper's conditions. Peng, [arXiv:1808.07988](https://arxiv.org/abs/1808.07988), found numerical violations in a model outside the paper's assumptions. We found no earlier proof.

### 140. Light can circle closer to a black hole than expected
Folder: [photonsphere-lower-bound-dominant-energy](photonsphere-lower-bound-dominant-energy) · [Write-up](photonsphere-lower-bound-dominant-energy/writeup.md)

- **Question.** Around a round black hole without charge or matter, light can circle at 3/2 times the radius of the horizon. Lü and Lyu, [arXiv:1911.02019](https://arxiv.org/abs/1911.02019), proposed that with matter present it can never circle closer than that. Hod, [arXiv:2012.03962](https://arxiv.org/abs/2012.03962), proved this under the dominant energy condition and a condition on the trace of the matter, with one extra assumption: a certain pressure function decreases steadily outwards. Is that assumption needed?
- **Result.** Yes. There is an explicit black hole that meets the two energy conditions everywhere outside the horizon, and its only circular orbit of light lies at about 1.33 times the horizon radius. The matter is given by its density and pressures, not by a named field theory.
- **How it is proved.** By hand, with an explicit formula for the metric. The matter is almost constant near the horizon and thins out like a charge further away.
- **Lean.** The counterexample is checked with nothing assumed, from the paper's equations and conditions, including that there is exactly one light orbit. The remark that the orbit can lie even closer is numerical and is not in Lean.
- **Earlier claims.** None found. Yang and Lü, [arXiv:2001.00027](https://arxiv.org/abs/2001.00027), had an example under the weak energy condition, which breaks the conditions used here. For matter with zero trace, Hod, [arXiv:2311.17462](https://arxiv.org/abs/2311.17462), proved a weaker bound of 6/5.
- **See also.** [Result 141](#141-how-close-light-can-circle-a-black-hole) shows that the bound does hold under a different energy condition.

### 141. How close light can circle a black hole
Folder: [photonsphere-lower-bound-strong-energy](photonsphere-lower-bound-strong-energy) · [Write-up](photonsphere-lower-bound-strong-energy/writeup.md)

- **Question.** The same bound of 3/2 as in [result 140](#140-light-can-circle-closer-to-a-black-hole-than-expected), now under the null, weak and strong energy conditions. Yang and Lü, [arXiv:2001.00027](https://arxiv.org/abs/2001.00027), conjectured it and proved it for round black holes under an extra condition on the pressure, their (2.15). Is that condition needed?
- **Result.** No. This removes the extra condition for round (spherically symmetric) black holes. Every circular orbit of light lies at 3/2 times the horizon radius or further out, and the black hole without matter shows that 3/2 is the exact limit. Only the null energy condition in the radial direction and the strong energy condition are used. The same proof gives the corresponding bound in every dimension from 4 on. Yang and Lü's conjecture for black holes that are not round stays open.
- **How it is proved.** By hand, from known ingredients. Under the strong energy condition a quantity called the Komar mass can only grow outwards. Together with the null energy condition this controls how fast the gravitational potential changes, and one integration gives the bound.
- **Lean.** The bound is checked with nothing assumed in dimension 4 and in every higher dimension. That it is sharp is checked in Lean in dimension 4, and by computer algebra in dimensions 4 to 7.
- **Earlier claims.** None found. Earlier proofs need an extra condition on the pressure, and Hod, [arXiv:2603.03421](https://arxiv.org/abs/2603.03421), still lists such a condition in March 2026. For matter with zero trace and nonnegative density the bound improves Hod's 6/5 ([arXiv:2311.17462](https://arxiv.org/abs/2311.17462)) to 3/2.

### 161. A 2007 energy bound for relativistic bosons fails
Folder: [hall-lucha-boson-lower-bound-fails](hall-lucha-boson-lower-bound-fails) · [Write-up](hall-lucha-boson-lower-bound-fails/writeup.md)

- **Question.** R. L. Hall and W. Lucha, *Binding energy of semirelativistic N-boson systems*, J. Phys. A 40 (2007) 6183, [arXiv:0704.3580](https://arxiv.org/abs/0704.3580), conjectured a lower bound E ≥ E\_c^L for the ground-state energy of N identical bosons with kinetic energy √(p² + m²) and an attractive pair potential V, by reduction to a scaled one-body problem (their eq. 2.11). They proved it for N = 3, and for N = 4 with m = 0; a companion preprint, [arXiv:0706.0710](https://arxiv.org/abs/0706.0710), claims a proof for m = 0 and every N.
- **Result.** The bound fails for every N ≥ 3 and every m ≥ 0. (A) The state inequality ⟨H⟩ ≥ ⟨H\_c⟩ on which all the proofs rest fails for every potential, so the proofs for N = 3, for N = 4 and for m = 0 do not hold. (B) The energy bound itself fails for an explicit smooth, increasing, confining potential. Caveat: that potential grows like exp(r²/4) and is not physical; for the linear and Coulomb-plus-linear potentials in the papers the bound is now unproved rather than disproved. The cases the authors cite as known by other arguments (harmonic oscillator, large-mass limit, static gravity) are not affected.
- **How it is proved.** (A) Momenta with two opposite particles and the rest at rest make the difference δ negative. (B) The potential is chosen so that a Gaussian is an exact zero-energy state of the model operator and E\_c^L = 0, while a small symmetric bump lowers the true N-body energy below 0.
- **Lean.** Not complete. Part A is complete. Part B is in Lean with the kinetic energy defined by subordination with the explicit heat kernel; two standard steps are by hand: that this form equals the Fourier definition of √(p² + m²), and reading E and E\_c^L as infima of these forms.
- **Earlier claims.** None found. Later papers use the 2007 bound as a valid lower bound: C. Semay, [arXiv:1307.5158](https://arxiv.org/abs/1307.5158), and Buisseret, Matagne and Semay, [arXiv:1006.4729](https://arxiv.org/abs/1006.4729). Hall and Lucha's 2009 follow-up ([arXiv:0908.2815](https://arxiv.org/abs/0908.2815)) uses a different reduction.

### 162. Zero-energy states of a supersymmetric spin-1/2 fermion chain
Folder: [santachiara-schoutens-ground-states](santachiara-schoutens-ground-states) · [Write-up](santachiara-schoutens-ground-states/writeup.md)

- **Question.** R. Santachiara and K. Schoutens, *Supersymmetric model of spin-1/2 fermions on a chain*, J. Phys. A 38 (2005), [arXiv:cond-mat/0503354](https://arxiv.org/abs/cond-mat/0503354), Section 2.4: "there is an obvious conjecture that supersymmetric ground states exist for general even L", from explicit results up to L = 14.
- **Result.** True. For every even L ≥ 4 the model has a zero-energy state with two empty sites, in the sector (L/2 − 1, L/2 − 1), and for every even L ≥ 6 one with four empty sites, in the sector (L/2 − 2, L/2 − 2), which is the family of sectors the paper reports.
- **How it is proved.** Zero-energy states are the cohomology of the supercharge. After a diagonal change of basis the paper's supercharge becomes a plain merge operator. For each sector an explicit closed vector is paired with a functional that vanishes on every image, and the pairing is nonzero. Reading the paper's sign formulas with the standard Jordan–Wigner sign does not give a nilpotent operator; the write-up lists the sign repairs used, and every nilpotent sign choice found is equivalent to the plain one.
- **Lean.** Not complete. The nonzero cohomology classes are in Lean for every even L, both for the plain operator and for the paper's amplitudes with the repaired signs, with the change of basis proved. The step from cohomology to zero-energy states uses the paper's algebra and inner product and is by hand.
- **Earlier claims.** None found.

### 163. Amplitude regions and non-crossing chord diagrams for every p
Folder: [phi-p-amplitude-regions-noncrossing-chords](phi-p-amplitude-regions-noncrossing-chords) · [Write-up](phi-p-amplitude-regions-noncrossing-chords/writeup.md)

- **Question.** F. Cachazo and N. Giménez Umbert, [arXiv:2205.02722](https://arxiv.org/abs/2205.02722) (2022), Conjecture 7.3: the regions of the φ^p global Schwinger formula, the zero set of a piecewise linear function H, correspond to non-crossing (p−2)-chord diagrams, with an explicit description of each region. N. Giménez Umbert and K. Yeats, [arXiv:2403.17051](https://arxiv.org/abs/2403.17051), proved the case p = 4 and conjectured a closed form for H for general p.
- **Result.** The region part of Conjecture 7.3 holds for every p: H vanishes exactly on the regions, the regions are disjoint and nonempty, and they are in bijection with the diagrams. The Giménez Umbert–Yeats closed form holds for every p ≥ 5. Not proved: the last clause, that the region contributions add up to all φ^p trees.
- **How it is proved.** Each term of H is nonnegative and vanishes unless an interval is isolated, so H = 0 exactly when every isolated interval has length divisible by p − 2. Grouping the points of equal value in each component into blocks of p − 2 then gives the unique diagram.
- **Lean.** Complete for the region part and the closed form, with the papers' definitions.
- **Earlier claims.** None found for general p. The case p = 4 is Giménez Umbert and Yeats's, by a different route.

### 169. Tadpole contact terms of the inverse KLT integrand
Folder: [inverse-klt-tadpole-contact-terms](inverse-klt-tadpole-contact-terms) · [Write-up](inverse-klt-tadpole-contact-terms/writeup.md)

- **Question.** C. Bartsch, K. Kampf, J. Novotný and J. Trnka, [arXiv:2602.15102](https://arxiv.org/abs/2602.15102) (JHEP 2026), define the loop-level contact terms κ\_(L,n) of the inverse KLT integrand by a quadratic recursion, eq. (4.53). From data up to 22 loops they conjecture that the tadpole terms are κ\_(2l,1) = ½ · 3^l/(4l − 1) · C\_(2l), with C the Catalan numbers, together with a closed form for their generating function (eq. (4.57)). They write that this relation could not be found in closed form.
- **Result.** Conjecture (4.57) holds for every l ≥ 1, closed form included. Conjecture (4.58) also holds, by hand only: for each L ≥ 1 the contact terms have the paper's form with a monic integer polynomial P\_L of degree exactly L, given by an explicit formula.
- **How it is proved.** Tutte's quadratic method. The recursion turns into a quadratic equation for a generating function in two variables. A resultant shows that the tadpole series is the unique root of an explicit polynomial, and the conjectured closed form is checked to be that root.
- **Lean.** Complete for (4.57) and its closed form, with the contact terms defined by the paper's recursion itself. The proof of (4.58) (Lagrange inversion and a 2-adic count) is by hand, not in Lean.
- **Earlier claims.** None found, including in the seven papers that cite it.

### 173. The stringy recursion for the inverse KLT kernel holds for all n
Folder: [stringy-associahedral-grid-recursion](stringy-associahedral-grid-recursion) · [Write-up](stringy-associahedral-grid-recursion/writeup.md)

- **Question.** Bartsch, Kampf, Podivín and Stalknecht, *Positive Geometry for Stringy Scalar Amplitudes*, Phys. Rev. Lett. 136, 011601 (2026), [arXiv:2508.20161](https://arxiv.org/abs/2508.20161), End Matter, eq. (37): a recursion for the diagonal entries of the inverse string KLT kernel derived from the associahedral grid. The authors call it "a small miracle" that the spurious poles conspire to give all contact terms, and verified it up to n = 10.
- **Result.** The recursion holds for every n ≥ 4, as an identity of meromorphic functions of the planar variables.
- **How it is proved.** In the variables u = cot(πα′X) the diagram sum is affine in each chord variable, with derivative a product of two smaller sums. A cotangent partial-fraction identity (Lagrange interpolation), evaluated at u = ±i, where the diagram sum factorizes, gives the recursion.
- **Lean.** Not complete. `Stringy.main_mz` and `Stringy.main_X` prove the recursion for Mizera's diagram formula (arXiv 1610.04230), in the u variables and in the paper's X variables with its shift. That this formula equals the inverse KLT kernel is Mizera's theorem (arXiv 1706.08527, Lemma 1), cited, not proved.
- **Earlier claims.** None found. arXiv 2602.15102 (Bartsch, Kampf, Novotný, Trnka) proves a different, cubic recursion, which is credited and re-proved here from the diagram sum.

### 174. The open entries in a review's fidelity tables all hold
Folder: [fidelity-review-open-entries](fidelity-review-open-entries) · [Write-up](fidelity-review-open-entries/writeup.md)

- **Question.** Y.-C. Liang, Y.-H. Yeh, P. E. M. F. Mendonça, R. Y. Teh, M. D. Reid and P. D. Drummond, "Quantum fidelity measures for mixed states", Rep. Prog. Phys. 82, 076001 (2019), [arXiv:1810.08034](https://arxiv.org/abs/1810.08034), mark several properties of candidate fidelities with "?" in Tables 3, 5 and 6 (no counterexample found) and say they are inclined to conjecture that these hold.
- **Result.** All of them hold. F\_C is jointly and separately concave; F\_N and F\_C do not decrease under a projective measurement (any pinching); F\_A is concave in each argument; arccos√F\_C and √(1−√F\_C) are metrics; arccos√F\_A is a metric. The remaining entry, √(1−F\_AM) as a metric, follows from Hästö's 2002 theorem and is credited to him.
- **How it is proved.** F\_C is a positive affine function of F\_N, and F\_C = cos²(φ/2), where φ is the angle between two unit vectors built from the states. A pinching is an orthogonal projection on matrices, which gives the monotonicity by Cauchy–Schwarz. Concavity of F\_A uses operator concavity of the square root and homogeneity.
- **Lean.** Complete for the F\_N, F\_C and F\_A entries, on density matrices, with the paper's definitions.
- **Earlier claims.** None found. Miszczak, Puchała, Horodecki, Uhlmann and Życzkowski (2009) used the same kind of embedding to show that arccos F\_N is a metric; Ma, Zhang and Chen (2008) checked A-fidelity metrics numerically. The joint concavity of F\_C follows directly from that of F\_N.

### 188. Extremal theories for three-dimensional gravity: no Monster symmetry for 2 ≤ k ≤ 8 and no Baby Monster symmetry at c = 72
Folder: [witten-extremal-theories-monster-symmetry](witten-extremal-theories-monster-symmetry) · [Write-up](witten-extremal-theories-monster-symmetry/writeup.md)

- **Question.** E. Witten ([arXiv 0706.3359](https://arxiv.org/abs/0706.3359), section 3) proposed extremal theories with c = 24k as duals of pure three-dimensional gravity and wrote: "This makes it tempting to speculate that the CFT's dual to three-dimensional gravity have M symmetry for all k." For supergravity he found "hints that supergravity may have monster symmetry at k\*=4 and baby monster symmetry at k\*=6". D. Gaiotto ([arXiv 0801.0988](https://arxiv.org/abs/0801.0988)) excluded the Monster at k = 2 and k\* = 4, and wrote: "Our strategy does not allow a clear cut conclusion about higher k ECFTs."
- **Result.** Theorem A: for 2 ≤ k ≤ 8, no simple, rational, C₂-cofinite, holomorphic vertex operator algebra of CFT type with c = 24k whose weights up to k are Virasoro descendants of the vacuum has the Monster in its automorphism group. No physical assumption is used. Theorem B: the extremal N=1 theory at c = 72 (Witten's k\* = 6) admits no faithful action of the Baby Monster, its double cover or the Monster, under stated hypotheses. So both of Witten's suggestions about sporadic symmetry fail in these ranges. k ≥ 9 is open, as is the existence of the theories.
- **How it is proved.** The trace of a 2A involution is a modular function for Γ₀(2) up to a character (Dong–Li–Mason); the anomalous character fails an integrality test. The orbifold theory of van Ekeren, Möller and Scheithauer turns the lowest twisted state into a field of a vertex operator algebra, and crossing symmetry of its four-point function against the Virasoro vacuum block excludes low twisted weights. Then the trace on the weight k + 1 space is too small for any Monster representation of that dimension. For Theorem B, the same expansion with supersymmetry limits the trace of any involution to 23 values, and no decomposition into Baby Monster representations fits both classes of involutions.
- **Lean.** Not complete: everything in Theorem A except the published theorems it cites; for Theorem B, only the finite last step. For Theorem A the results taken from the literature (modularity of twisted traces, the orbifold theory, the projective action of 2.B, the character table, crossing symmetry) enter as stated hypotheses, and the file does not define vertex operator algebras. The numerical hypotheses are shown to be consistent by a Lean instance at k = 1 (the Moonshine module with an involution of class 2B); consistency of the full list is not shown. For Theorem B the trace formula and the character values are inputs, checked by scripts in exact arithmetic and with the GAP character table library.
- **Earlier claims.** None found for k ≥ 3 or for the Baby Monster: papers citing Witten's paper that mention the Monster, and all papers citing Gaiotto, Gaberdiel ([arXiv 0707.4073](https://arxiv.org/abs/0707.4073)) and van Ekeren–Möller–Scheithauer ([arXiv 1507.08142](https://arxiv.org/abs/1507.08142)), were searched in full text. G. Höhn ([arXiv 0801.1822](https://arxiv.org/abs/0801.1822)) excluded the Monster at c = 48 by an orbifold argument, and Tuite–Van ([arXiv 1401.5229](https://arxiv.org/abs/1401.5229)) give a condition at c = 48. Maloney–Witten and Duncan–Frenkel describe the k = 2 results as if general; the published arguments cover k = 2 only. Public notes of the-omega-institute (trureturing-requests issues 1236, 1238 and 1240, December 2026) use the same method at c = 48 and 72 without a Monster conclusion.

## Computer science

### 90. Entropy of one-letter languages
Folder: [unary-language-topological-entropy](unary-language-topological-entropy) · [Write-up](unary-language-topological-entropy/writeup.md)

- **Question.** Starke, *Exploring the topological entropy of formal languages*, Theoret. Comput. Sci. 849 (2021), [arXiv:1801.07321](https://arxiv.org/abs/1801.07321), Conjecture 3.11. The topological entropy of a formal language measures how fast its complexity grows. Over an alphabet with one letter it lies between 0 and 1. Does every value in between occur?
- **Result.** Yes. For every number h from 0 to 1 there is a language over one letter with entropy exactly h.
- **How it is proved.** By hand. Such a language is an infinite string of zeros and ones. Free letters are placed at a set of positions with density h, and all other letters are 0.
- **Lean.** The full conjecture is checked with nothing assumed.
- **Earlier claims.** None found. Specialists in symbolic dynamics may not find the statement surprising. The journal version of the paper was not read.

### 91. A second cycle through given vertices
Folder: [second-cycle-through-vertex-set](second-cycle-through-vertex-set) · [Write-up](second-cycle-through-vertex-set/writeup.md)

- **Question.** Abu-Affash, Carmi and Parush Tzur, *Dual power assignment via second Hamiltonian cycle*, J. Comput. System Sci. 93 (2018), [arXiv:1402.5783](https://arxiv.org/abs/1402.5783), Conjectures 2.1 and 2.2. A graph has a cycle through exactly the vertices of a set Γ, and stays connected when the edges of the cycle are removed. Is there always a second cycle through all of Γ?
- **Result.** Yes. Both conjectures are true. With the paper's Theorem 4.2, a simple known algorithm for the smallest strongly connected spanning subgraph of a symmetric directed graph is then within a factor 3/2 of the best possible. The factor itself was already known, from a more complicated algorithm.
- **How it is proved.** By hand. A suitable subgraph is chosen, and a parity theorem of Cameron and Thomassen (2020) says that the number of such cycles in it is even. There is one, so there are at least two.
- **Lean.** Both conjectures are checked with nothing assumed, including a proof of the parity theorem. The consequence for the algorithm is not in Lean.
- **Earlier claims.** None found. The journal version of the paper was not available to read.

### 92. Codes for magnetic recording
Folder: [grain-correcting-codes-fractional-covering](grain-correcting-codes-fractional-covering) · [Write-up](grain-correcting-codes-fractional-covering/writeup.md)

- **Question.** Kashyap and Zémor, *Upper bounds on the size of grain-correcting codes*, IEEE Trans. Inform. Theory 60 (2014), [arXiv:1302.6154](https://arxiv.org/abs/1302.6154), Conjecture 3.1. Grains on a magnetic track can overwrite a bit with the bit before it. For t such errors, the authors conjecture an inequality that bounds how many codewords a correcting code can have. They proved it for t = 1, 2 and 3.
- **Result.** The inequality holds for every t and every length, and so does the bound on the size of codes. A stronger conjecture in the same paper, 4.1, is not addressed.
- **How it is proved.** By hand. An explicit one-to-one map proves an average version of the inequality, which the authors had suggested. The Cauchy–Schwarz inequality does the rest.
- **Lean.** The conjecture and the bound on codes are checked with nothing assumed.
- **Earlier claims.** None found. The journal version still lists the conjecture as open. One later paper, by Sharov and Roth, was read only in its abstract.

### 93. Subtraction games with a score
Folder: [cumulative-subtraction-duality](cumulative-subtraction-duality) · [Write-up](cumulative-subtraction-duality/writeup.md)

- **Question.** Cohensius, Larsson, Meir and Wahlstedt, *Cumulative subtraction games*, Electron. J. Combin. 26(4) (2019), P4.52, [arXiv:1805.09368](https://arxiv.org/abs/1805.09368), Conjecture 16. Two players take turns removing between a and m pebbles from a heap, and each scores the number they remove. For a fixed m, the point from which taking m is always best depends on a. The authors saw an unexplained duality in the values that occur: the gaps between them equal their multiplicities in reverse order.
- **Result.** The duality is true for every m, and so is the conjectured number of different values, ⌊√(4m − 7)⌋. The best play is also given exactly for every heap.
- **How it is proved.** By hand. An explicit formula for best play turns the question into a known pattern in the values of ⌊N/d⌋.
- **Lean.** The full conjecture is checked with nothing assumed. The paper's formula for the duality has a slip in its indices. We prove the version that matches the paper's own example.
- **Earlier claims.** None found. The journal PDF could not be opened.

### 94. Shortest unique substrings
Folder: [shortest-unique-substrings-counterexample](shortest-unique-substrings-counterexample) · [Write-up](shortest-unique-substrings-counterexample/writeup.md)

- **Question.** Mieno, Inenaga, Bannai and Takeda, *Tight bounds on the maximum number of shortest unique substrings*, CPM 2017, [arXiv:1609.07220](https://arxiv.org/abs/1609.07220). For each position in a string, take the shortest substrings that contain it and occur only once. For strings of length n over an alphabet of σ letters, is the largest possible number of such substrings n + σ − 2?
- **Result.** No. The string `abbbc` has 7, one more than the conjecture allows. For every σ ≥ 3 the conjecture fails at every length n ≥ 2σ + 5. For two letters it fails for `aabaaaabb`, and computer searches found failures at every length from 12 to 26. The true maximum is open.
- **How it is proved.** By hand for the general family, starting from small examples found by computer.
- **Lean.** The family for σ ≥ 3 and the two small examples are checked with nothing assumed. The other statements about two letters are by computer only.
- **Earlier claims.** None found. One survey (Abedin, Külekci and Thankachan, 2020) was read only in part.

### 95. Sets that correct erasures
Folder: [erasure-correcting-sets-lower-bound](erasure-correcting-sets-lower-bound) · [Write-up](erasure-correcting-sets-lower-bound/writeup.md)

- **Question.** Hollmann and Tolhuizen, *On parity check collections for iterative erasure decoding that correct all correctable erasure patterns of a given size*, IEEE Trans. Inform. Theory 53 (2007), [arXiv:cs/0507068](https://arxiv.org/abs/cs/0507068), Conjecture 5.5. For codes with r check equations, how many combinations of these equations does a simple decoder need to repair every repairable loss of r − 1 symbols? The authors conjecture 2^(r−1) − 1.
- **Result.** Partial. At least 3·2^(r−3) are needed for every r ≥ 3. The best bound we found in the literature was 2^(r−2) + 1, so the bound rises from about half to about three quarters of the conjectured value. A computer search confirms the conjecture for r up to 6. It stays open for r ≥ 7.
- **How it is proved.** The bound is proved by hand, by a counting argument with hyperplanes. The small cases use a SAT solver.
- **Lean.** The lower bound is checked with nothing assumed. The cases r ≤ 6 are not in Lean.
- **Earlier claims.** None found. The IEEE version of the paper with the previous bound (Ahlswede and Aydinian) could not be read.

### 96. Stopping redundancy of MDS codes (Schwartz–Vardy)
Folder: [mds-stopping-redundancy](mds-stopping-redundancy) · [Write-up](mds-stopping-redundancy/writeup.md)

- **Question.** Schwartz and Vardy, *On the stopping distance and the stopping redundancy of codes*, IEEE Trans. Inform. Theory 52 (2006), [arXiv:cs/0503058](https://arxiv.org/abs/cs/0503058). Simple iterative decoders work better when a code is described by more parity checks than necessary. The stopping redundancy is the least number of checks for which such a decoder repairs every pattern of fewer than d lost symbols, where d is the minimum distance. For MDS codes, a family that includes the Reed–Solomon codes, does it depend only on the length and the dimension, and not on the particular code or field?
- **Result.** Yes, for every linear MDS code over every finite field. Han, Siegel and Roth had proved this for d ≤ 5, and in an asymptotic sense when d or the dimension is small compared with the square root of the length.
- **How it is proved.** By hand. Only the positions of the nonzero entries of the checks matter. Unless the field is as small as it can be, every set of positions that is large enough occurs in a check, so the question is purely about sets. The remaining small fields are treated separately.
- **Lean.** The full conjecture is checked with nothing assumed.
- **Earlier claims.** **Claimed earlier** by Yang-Guang Yang, in a hand proof posted on [GitHub](https://github.com/yangyangguang1991-tech/information-and-coding-01) (entry IC-01-C01, repository created 18 December 2026). Our proof was found separately and adds a full Lean proof. Yang's proof is of the Han–Siegel conjecture ([result 97](#97-stopping-redundancy-and-single-exclusion-numbers-hansiegel)), which implies this one.

### 97. Stopping redundancy and single-exclusion numbers (Han–Siegel)
Folder: [han-siegel-stopping-redundancy-conjecture](han-siegel-stopping-redundancy-conjecture) · [Write-up](han-siegel-stopping-redundancy-conjecture/writeup.md)

- **Question.** Han and Siegel, *On the stopping redundancy of MDS codes*, Proc. IEEE ISIT 2006, Conjecture 3, repeated in Han, Siegel and Roth, IEEE Trans. Inform. Theory 55 (2009), [arXiv:0712.2857](https://arxiv.org/abs/0712.2857). Is the stopping redundancy of an MDS code of length n and minimum distance d equal to the single-exclusion number S(n, d − 2), a number defined only by families of sets?
- **Result.** Yes, for every linear MDS code with 2 ≤ d ≤ n. This implies the Schwartz–Vardy conjecture of [result 96](#96-stopping-redundancy-of-mds-codes-schwartzvardy). The value of S(n, d − 2) itself is a separate problem, and result 98 treats one range of it.
- **How it is proved.** By hand. Result 96 turns the question into one about families of sets of different sizes. A short exchange argument then shows that larger sets never help.
- **Lean.** The full conjecture is checked with nothing assumed, including everything that it uses from result 96.
- **Earlier claims.** **Claimed earlier** by Yang-Guang Yang, in a hand proof posted on [GitHub](https://github.com/yangyangguang1991-tech/information-and-coding-01) (entry IC-01-C01, repository created 18 December 2026). Our proof was found separately and adds a full Lean proof.

### 98. Growth of the single-exclusion number
Folder: [single-exclusion-number-fixed-k-asymptotics](single-exclusion-number-fixed-k-asymptotics) · [Write-up](single-exclusion-number-fixed-k-asymptotics/writeup.md)

- **Question.** Han, Siegel and Roth, *Single-exclusion number and the stopping redundancy of MDS codes*, IEEE Trans. Inform. Theory 55 (2009), [arXiv:0712.2857](https://arxiv.org/abs/0712.2857), Section V. For a fixed dimension k, how does S(n, n − k − 1) grow with n? Is it asymptotic to C(n, k)/k, where C(n, k) is the binomial coefficient?
- **Result.** No, for every k ≥ 2. It is asymptotic to 2·C(n, k)/(2k + 1), and it is never smaller than that for n ≥ k + 2. By [result 97](#97-stopping-redundancy-and-single-exclusion-numbers-hansiegel), this is also the growth of the stopping redundancy of MDS codes of dimension k. The paper's second question, a comparison with Turán numbers, is settled only for fixed k.
- **How it is proved.** By hand. The lower bound is a counting argument. The upper bound is a random construction, which uses a published theorem of Kang, Kühn, Methuku and Osthus on nearly perfect matchings in hypergraphs.
- **Lean.** Only the lower bound is checked, for the single-exclusion number and for the stopping redundancy of MDS codes. The upper bound, and so the exact constant, is proved by hand only.
- **Earlier claims.** None found for the growth question. The link to stopping redundancy, which is the Han–Siegel conjecture ([result 97](#97-stopping-redundancy-and-single-exclusion-numbers-hansiegel)), was claimed earlier by Yang-Guang Yang. [Destopirow/open-math-notes](https://github.com/Destopirow/open-math-notes) claims a related comparison with Turán numbers when k grows with n, not for fixed k. We have not checked it.

### 110. A pivot rule that cannot visit every corner of a cube
Folder: [least-used-direction-no-hamiltonian-path](least-used-direction-no-hamiltonian-path) · [Write-up](least-used-direction-no-hamiltonian-path/writeup.md)

- **Question.** Aoshima, Avis, Deering, Matsumoto and Moriyama, *On the existence of Hamiltonian paths for history based pivot rules on acyclic unique sink orientations of hypercubes*, Discrete Applied Math. 160 (2012), [arXiv:1110.3014](https://arxiv.org/abs/1110.3014), Section 3.3. A pivot rule tells the simplex method which edge to follow next. On an abstract model of a cube, can a rule that looks at its own history be led through every corner? The authors conjecture that above dimension 6 this can happen only for Zadeh's rule. They proved it for every other rule they studied except the least-used-direction rule.
- **Result.** The conjecture is true for the least-used-direction rule, in every dimension from 7 on and however ties are broken. This excludes only paths through all corners. Whether the rule can take other very long paths is a separate question.
- **How it is proved.** By hand. In every face of the cube only one corner has all its edges pointing out. This forces nearly every step of the path, and each of the few remaining branches gets stuck.
- **Lean.** The full result is checked with nothing assumed, from the definitions of the orientation and the rule.
- **Earlier claims.** None found. Deering's thesis (McGill, 2010) reports that there are no such paths in dimensions 6 to 8, without a general proof.

### 115. Fair division with a priority order
Folder: [priority-envy-fair-division-counterexample](priority-envy-fair-division-counterexample) · [Write-up](priority-envy-fair-division-counterexample/writeup.md)

- **Question.** Freeman, Shah and Vaish, *Best of both worlds: ex-ante and ex-post fairness in resource allocation*, EC 2020, [arXiv:2005.14122](https://arxiv.org/abs/2005.14122). Goods that cannot be split are shared among agents. An allocation is wanted that is efficient (Pareto optimal), envy-free up to one good, and in which no agent envies an agent of lower priority. Does one always exist?
- **Result.** Yes for one or two agents, and no for every larger number. The smallest example here has three agents and five goods, with all values between 1 and 4. The other open questions in the paper stay open.
- **How it is proved.** By hand. In the example, a short case analysis shows that a fair allocation respecting the priorities can always be improved. Each further agent brings one good that only they want.
- **Lean.** The full result is checked with nothing assumed, for all finite sets of agents and goods.
- **Earlier claims.** None found. For two agents, Aziz et al. ([arXiv:2608.08966](https://arxiv.org/abs/2608.08966)) prove stronger statements with a similar method.

### 116. Boolean patterns in tables and their lattices
Folder: [boolean-suborders-concept-lattices](boolean-suborders-concept-lattices) · [Write-up](boolean-suborders-concept-lattices/writeup.md)

- **Question.** Koyda and Stumme, *Boolean substructures in formal concept analysis*, ICFCA 2021, [arXiv:2104.07159](https://arxiv.org/abs/2104.07159), Conjecture 1. Formal concept analysis turns a table of objects and attributes into a lattice. If no two rows and no two columns are equal, does the lattice contain at least as many Boolean patterns of dimension k as the table does?
- **Result.** Yes for every k ≥ 3, and trivially for k = 0. No for k = 1 and k = 2, with tables of four objects and four attributes.
- **How it is proved.** By hand. Each pattern in the table is sent to a pattern in the lattice, using the objects at the bottom and the attributes at the top. For k ≥ 3 both can be read off again, so different patterns stay different.
- **Lean.** The full result is checked with nothing assumed.
- **Earlier claims.** None found. Koyda's PhD thesis (Kassel, 2023) covers the same topic and could not be opened, so an overlap cannot be ruled out.

### 117. Codes whose trace code is as large as possible
Folder: [maximum-trace-dimension-multipliers](maximum-trace-dimension-multipliers) · [Write-up](maximum-trace-dimension-multipliers/writeup.md)

- **Question.** Erdélyi, Hegedüs, Kiss and Nagy, *On linear codes with random multiplier vectors and the maximum trace dimension property*, J. Math. Cryptology 18 (2024), [arXiv:2309.00687](https://arxiv.org/abs/2309.00687). Codes used in cryptography are often made by rescaling the coordinates of a code over a large field and taking traces down to a smaller one. If the result has the largest possible dimension, then every subcode of the first code must use enough coordinates. Is that condition also sufficient for some rescaling to work?
- **Result.** Yes. A rescaling that works exists exactly when every subcode of dimension i uses at least i·m coordinates, where m is the degree of the field extension.
- **How it is proved.** By hand. The question becomes one of choosing one vector from each of several subspaces so that they span the whole space, which a classical theorem of Rado answers.
- **Lean.** The full result is checked with nothing assumed, including the version of Rado's theorem that is used.
- **Earlier claims.** None found. The journal version still states it as a conjecture.

### 118. Small graphs where every flip makes a cycle
Folder: [small-fully-blocked-digraphs](small-fully-blocked-digraphs) · [Write-up](small-fully-blocked-digraphs/writeup.md)

- **Question.** Bom, Unger and Vogtenhuber, [arXiv:2510.22862](https://arxiv.org/abs/2510.22862) (2025), Section 5. In a fully blocked digraph there is no directed 3-cycle, but reversing any edge creates one. The authors built one with 12,276 vertices, and used it to refute a conjecture of Unger and Krebs on removing 3-cycles one flip at a time. Are there smaller ones? Can every edge lie in at most three triangles, the lowest possible limit?
- **Result.** Yes to both. A graph with 15 vertices works, and each of its edges lies in exactly three triangles. A separate graph with 25 vertices is a direct and much smaller counterexample to the Unger–Krebs conjecture: every flip increases the number of directed 3-cycles.
- **How it is proved.** By hand. Both graphs are circular, so only a few edges need checking. A computer search found no fully blocked digraph with 14 or fewer vertices.
- **Lean.** Both graphs and their properties are checked from the definitions. That 15 is the minimum rests on the computer search only.
- **Earlier claims.** None found for these graphs. The Unger–Krebs conjecture was already refuted in the paper above.

### 119. Best responses that go round in circles
Folder: [alternating-best-response-cycling](alternating-best-response-cycling) · [Write-up](alternating-best-response-cycling/writeup.md)

- **Question.** Bakshi and Sinha, *On zero-sum two person perfect information stochastic games*, [arXiv:2302.07151](https://arxiv.org/abs/2302.07151) (2023), Section 4. Their algorithm lets the two players answer each other in turn with a best strategy. They say that it stops after finitely many steps, citing a conjecture of Raghavan and Syed. Google DeepMind's Lean library states this termination claim as an open conjecture. Is it true?
- **Result.** No. In a game with four states and two actions in each, the algorithm repeats the same two pairs of strategies forever, although every best response is unique. The paper's theorem that optimal strategies exist is not affected.
- **How it is proved.** By hand, with explicit formulas for the values of the four pairs of strategies involved.
- **Lean.** The counterexample is checked with nothing assumed, against the statement in DeepMind's library.
- **Earlier claims.** None found. That simple schemes of this kind can cycle is well known. The paper of Raghavan and Syed could not be read, so this is not a claim about their own conjecture. Its abstract describes a different algorithm, for discounted games.

### 120. A chocolate-bar game with even slope
Folder: [chocolate-bar-even-slope](chocolate-bar-even-slope) · [Write-up](chocolate-bar-even-slope/writeup.md)

- **Question.** Miyadera, Manabe and Nakamura, *Previous player's positions of impartial three-dimensional chocolate-bar games*, [arXiv:2205.11884](https://arxiv.org/abs/2205.11884) (2022), Conjecture 1. Two players take turns cutting a three-dimensional chocolate bar whose height is limited by ⌊(x+z)/k⌋. For certain even k and bars that are not too large, are the losing positions exactly those where the Nim sum of the three sizes is zero?
- **Result.** Yes, for every k and every size covered by the conjecture.
- **How it is proved.** By hand. Each size is split into a high and a low part. The size limit keeps the height below the splitting point, and following the carries shows how the players can answer each other.
- **Lean.** The full conjecture is checked with nothing assumed, as stated in Google DeepMind's library.
- **Earlier claims.** None found for the full statement. DeepMind's library proves the case a = 0. Result 932 of [muhammadsqlan/math-with-ai](https://github.com/muhammadsqlan/math-with-ai) covers the losing positions of height two for every even k. [LuminaBench/solved-conjectures](https://github.com/LuminaBench/solved-conjectures) proves a corrected form of the paper's other conjecture.

### 121. Shortening words by removing a repeat
Folder: [square-reduction-out-degree](square-reduction-out-degree) · [Write-up](square-reduction-out-degree/writeup.md)

- **Question.** Grytczuk and Stankiewicz, *Square-free reducts of words*, [arXiv:2011.12822](https://arxiv.org/abs/2011.12822) (2020), Conjecture 3. If a word contains the same block twice in a row, one copy may be deleted. Can a word of length n be turned into at most n different words by one such deletion?
- **Result.** Yes, and at most n − 1, over every alphabet. This is not the exact maximum: for binary words of length 22 it is 16.
- **How it is proved.** By hand, following the proof of the runs theorem of Bannai et al. (2017). Each different result is given its own position in the word.
- **Lean.** The full result is checked with nothing assumed. A remark in the write-up on Conjecture 4 of the paper is by hand.
- **Earlier claims.** None found for this conjecture. Problem 1 and Conjecture 1 of the same paper were answered by P. Graham ([6/clank-lab](https://github.com/6/clank-lab)).

### 122. Pure LCD codes over fields of even size
Folder: [pure-lcd-even-characteristic](pure-lcd-even-characteristic) · [Write-up](pure-lcd-even-characteristic/writeup.md)

- **Question.** Maouche, *Pure LCD codes*, Finite Fields Appl. 89 (2023), [arXiv:2306.00285](https://arxiv.org/abs/2306.00285), Conjecture 4.1. A linear code is LCD if it meets its dual code only in zero, and pure LCD if this survives every rescaling of the coordinates. Are there no pure LCD codes over fields with 4, 8, 16, ... elements?
- **Result.** There are none among codes with minimum distance at least 2 and dimension k with 1 ≤ k < n. Without these conditions the printed conjecture is false for degenerate codes, as Google DeepMind's library already notes.
- **How it is proved.** By hand. A rescaling that breaks the property exists if a certain determinant is zero for some nonzero weights. The determinant is linear in each weight, and four field elements leave enough room to make it zero.
- **Lean.** The full result is checked with nothing assumed, as stated in DeepMind's library.
- **Earlier claims.** None found for the general statement. DeepMind's library proves the case k = 1. Chen ([arXiv:2206.14516](https://arxiv.org/abs/2206.14516), Theorem 4.1) and Bhowmick, Dalai and Mesnager ([arXiv:2511.18779](https://arxiv.org/abs/2511.18779), Theorem 3.3) proved related results under extra conditions.

### 123. A linear program for dots in a triangle
Folder: [dots-in-triangles-lp](dots-in-triangles-lp) · [Write-up](dots-in-triangles-lp/writeup.md)

- **Question.** Blackburn, Paterson and Stinson, *Putting dots in triangles*, J. Combin. Math. Combin. Comput. 78 (2011), [arXiv:0910.4325](https://arxiv.org/abs/0910.4325), Conjecture 3.1. Dots are placed in a triangle of cells with at most one in each row, column and diagonal. If fractions of dots are allowed, this becomes a linear program. Is its optimum given by the three formulas the authors guessed?
- **Result.** Yes, for every n. The upper bound for all n and the case n = 3t+1 are already in the paper. The new part is a best fractional placement for n = 3t and n = 3t+2. This is a modest result about the linear program only.
- **How it is proved.** By hand. The weight of a cell is a sum of three terms, one for its row, one for its column and one for its diagonal, and every line can then be added up exactly.
- **Lean.** The full conjecture is checked with nothing assumed, including the authors' upper bound.
- **Earlier claims.** None found for the two remaining cases.

### 124. Eliminating strategies by regret takes longer than guessed
Folder: [iterated-regret-minimization-rounds](iterated-regret-minimization-rounds) · [Write-up](iterated-regret-minimization-rounds/writeup.md)

- **Question.** Halpern and Pass, *Iterated regret minimization: a new solution concept*, Games Econ. Behav. 74 (2012), [arXiv:0810.3023](https://arxiv.org/abs/0810.3023), Section 3.4. In each round every player keeps only the strategies whose largest possible regret is smallest, and this is repeated until nothing changes. The authors conjecture that the number of rounds is never more than the number of strategies of the player who has most, for pure and for mixed strategies.
- **Result.** False for pure strategies. A game with three strategies for each of two players needs four rounds. For every k ≥ 1 there is a two-player game with k + 1 strategies each that needs exactly 2k rounds, the most possible, so the conjectured bound can be missed by any amount. With n players and two strategies each, n rounds can be needed. The question for mixed strategies alone stays open here.
- **How it is proved.** By hand. The payoffs are chosen so that the two players take turns, each deleting one strategy per round.
- **Lean.** The counterexamples are checked with nothing assumed, including both families for every size.
- **Earlier claims.** None found. Two works that cite the paper could not be opened.

### 134. The Z-channel sphere packing bound for every radius
Folder: [z-channel-sphere-packing-all-radii](z-channel-sphere-packing-all-radii) · [Write-up](z-channel-sphere-packing-all-radii/writeup.md)

- **Question.** Fazeli, Vardy and Yaakobi, *Generalized sphere packing bound*, IEEE Trans. Inform. Theory 61 (2015), 2313–2334, [arXiv:1401.6496](https://arxiv.org/abs/1401.6496). In the Z channel, transmission errors can only turn ones into zeros. The authors bound the size of codes that correct r such errors by a linear program, and give a formula for its solution. They proved the formula for r up to 20 with the help of a computer and conjectured it for every r.
- **Result.** The formula is optimal for every r and every word length n.
- **How it is proved.** By hand. Combining two neighbouring equations shows that the proposed weights are never negative, and the same trick works for the dual program. The two solutions then certify each other. This replaces the separate computer check for each r.
- **Lean.** The full conjecture is checked with nothing assumed, for the linear program over all words of length n as well as for the reduced one.
- **Earlier claims.** None found. The journal version, read through an automatic summary, still states the general case as a conjecture. Of the 53 papers listed as citing it, all titles and the text of about nine were checked.

### 164. The exact gap number of the Johnson incidence graphs
Folder: [johnson-incidence-gap-number-l2](johnson-incidence-gap-number-l2) · [Write-up](johnson-incidence-gap-number-l2/writeup.md)

- **Question.** V. Cohen-Addad, Karthik C. S. and E. Lee, *Johnson Coverage Hypothesis*, SODA 2022, [arXiv:2111.10912](https://arxiv.org/abs/2111.10912), Section 5. Open Problem 5.3 asks whether the gap number γ₂ of the Johnson incidence graphs is at least 2 (they suspected γ₂ ≤ 2); Open Problem 5.4 asks for a closed form of γ\_p.
- **Result.** No: γ₂ = √3, not attained. More precisely, g₂(J(q,t))² = 2 + √(t(q−t+1)/((t−1)(q−t))) for every t ≥ 2 and q ≥ t + 1. For 1 ≤ p ≤ 2, γ\_p = 3^(1/p), which answers Open Problem 5.4 on that range.
- **How it is proved.** An explicit embedding gives the lower bound, and a dual certificate built from the Johnson scheme gives the matching upper bound. In Lean, the upper bound for γ₂ and γ\_p uses a three-step random walk inequality instead.
- **Lean.** Complete for γ₂ = √3 and γ\_p = 3^(1/p) (1 ≤ p ≤ 2), with the paper's definitions. The exact value for each finite J(q,t) and the extension to J(q,t,s) are by hand.
- **Earlier claims.** None found. The lower bound γ₂ ≥ √3 is the authors' Lemma 3.8.

### 165. A rook problem from cyclic convolutional codes is Hall's 1952 theorem
Folder: [cyclic-convolutional-codes-modified-rook-problem](cyclic-convolutional-codes-modified-rook-problem) · [Write-up](cyclic-convolutional-codes-modified-rook-problem/writeup.md)

- **Question.** H. Gluesing-Luerssen and F.-L. Tsang, *A matrix ring description for cyclic convolutional codes*, Adv. Math. Commun. 2 (2008), [arXiv:0708.1343](https://arxiv.org/abs/0708.1343), Problem 4.5, the "modified rook problem". Let D̂ be the n × n matrix with entries b − a mod n. Given r₁, …, r\_k in {0, …, n − 1}, can they be found in D̂ in pairwise different rows and columns? The authors proved it for k ≤ (n + 1)/2 and checked n ≤ 10 by computer, and by their Theorem 4.8 a yes for every k ≤ n − 1 gives σ-cyclic convolutional codes for every dimension and every list of Forney indices.
- **Result.** Yes: solvable if and only if k ≤ n − 1, or k = n and r₁ + ⋯ + r\_n ≡ 0 (mod n). The open problem is a restatement of M. Hall's 1952 theorem on abelian groups (Proc. Amer. Math. Soc. 3 (1952) 584–587). What is new here is noticing this, plus the Lean proof.
- **How it is proved.** The problem asks for distinct i\_l with i\_l + r\_l also distinct in ℤ/n, which is Hall's theorem. The write-up gives Hall's exchange argument as the orbit of one permutation.
- **Lean.** Complete. Hall's theorem is proved for every finite abelian group (`HallRook.realizable_full_iff`), and `HallRook.modified_rook` states the answer with the paper's matrix D̂. The step from the rook problem to codes is the authors' theorem and is not formalized.
- **Earlier claims.** None found for the problem. Hall's theorem is classical. We found no earlier formal proof of it: [mathdiscoveries/ryser-latin-transversals](https://github.com/mathdiscoveries/ryser-latin-transversals) formalizes only the necessity direction.

### 170. The Dual Integrality conjecture for causal bounds is false
Folder: [causal-bounds-dual-integrality](causal-bounds-dual-integrality) · [Write-up](causal-bounds-dual-integrality/writeup.md)

- **Question.** M. Shridharan and G. Iyengar, *Scalable Computation of Causal Bounds* (ICML 2022, Conjecture 4.1; JMLR 2023, [arXiv:2308.02709](https://arxiv.org/abs/2308.02709), Conjecture 13), conjecture that the dual linear programs for the best lower and upper bounds on a causal query always have optimal solutions with values in {−1, 0, 1}. The conjecture motivates their greedy heuristic.
- **Result.** False, for both bounds, on a graph with five binary variables (Z₁ → X → Y → W, Z₀ → Y). The exact lower bound is 3/8, while every integer-valued feasible dual solution gives at most 1/4. The exact upper bound is 5/8, while every integer-valued one gives at least 3/4.
- **How it is proved.** An explicit model with eight response types gives the primal side, and an explicit half-integer dual solution, checked against all 144 valid hyperarcs, gives the matching bound. Since every observed probability is 0 or 1/4, an integer dual solution has value in ¼ℤ.
- **Lean.** Complete. The paper's graphs, queries, valid hyperarcs and both dual programs are defined in general.
- **Earlier claims.** None found. M. Shridharan's 2025 Columbia PhD thesis on the same topic could not be read.

### 175. Three improper Gaussian process kernels are valid in every dimension
Folder: [improper-kernels-every-dimension](improper-kernels-every-dimension) · [Write-up](improper-kernels-every-dimension/writeup.md)

- **Question.** L. Ambrogioni, *Stationarity without mean reversion in improper Gaussian processes* (ICML 2024, [arXiv:2310.02877](https://arxiv.org/abs/2310.02877)), proves in one dimension that the Smooth Walk kernel −r tanh(r/l) and the Gaussian Walk and Matérn Walk kernels −∫|w| k(r−w) dw are conditionally positive definite, and conjectures (Supplement F) that they are valid in every dimension.
- **Result.** True for all three, in every dimension and every real inner product space, for every length scale and every Matérn smoothness ν > 0. More generally, the walk kernel of any Gaussian mixture k = ∫ e^(−σt²) dμ(σ) with |w|k(w) integrable is conditionally positive definite in every dimension.
- **How it is proved.** The partial fractions of tanh and the identity |r−w| + |r+w| = 2|w| + 2(r−|w|)₊ write each kernel as a constant plus a mixture of Gaussians in r, and the constant drops out of the quadratic form.
- **Lean.** Complete, with the kernels as the paper defines them. The step to the paper's closed forms (29) and (30) is by hand.
- **Earlier claims.** None found. The method (Schoenberg's Gaussian mixtures, Bernstein functions) is classical.

### 176. The log factor in an episode-count lemma is not needed
Folder: [episode-count-log-factor](episode-count-log-factor) · [Write-up](episode-count-log-factor/writeup.md)

- **Question.** V. Boone and B. Gaujal, *The Regret of Exploration and the Control of Bad Episodes in Reinforcement Learning* (ICML 2023), Lemma 13: an integer sequence with x\_1 = 1 and x\_(n+1) ≥ (1 + (λx\_n/T)^ω) x\_n has at most 3 (T/λ)^(ω/(ω+1)) log T terms up to T. They conjecture that the factor log T is not necessary. Boone's 2024 thesis repeats the conjecture.
- **Result.** True for fixed λ and ω: at most (1 + 2/ω)(T/λ)^(ω/(ω+1)) + 3 + Λ terms, where Λ is of size log log λ and is 0 for λ ≤ 2. The power is optimal. With one constant for all λ ≤ T the conjecture fails, so a term like Λ is needed. By hand: the algorithm UCRL2-PT then has O(√T) episodes instead of O(√T log T) for fixed confidence.
- **How it is proved.** While λx\_n/T ≤ 1, the quantity x\_n^(−ω) drops by a fixed amount at each step (Bernoulli's inequality). After that the sequence grows doubly exponentially.
- **Lean.** Not complete. The lemma without log T, the conjecture and both sharpness statements are complete. The episode count of the algorithm is by hand and uses the paper's Lemmas 2 to 4.
- **Earlier claims.** None found. A later rule by Boone (COLT 2025) uses only O(log T) episodes; this result is about the 2023 algorithm.

### 177. A strongly regular semilattice without the ideal-extension property
Folder: [strongly-regular-semilattice-ie-counterexample](strongly-regular-semilattice-ie-counterexample) · [Write-up](strongly-regular-semilattice-ie-counterexample/writeup.md)

- **Question.** A. Barg, L. V. Felix, M. Firer and M. V. P. Spreafico, *Linear codes on posets with extension property*, Discrete Math. 317 (2014), [arXiv:1304.2263](https://arxiv.org/abs/1304.2263), conjecture that strongly regular semilattices have the ideal-extension property: isomorphic ideals of the poset are mapped onto each other by an automorphism. This property decides when poset-metric isometry orbits are determined by the ideal of a vector's support.
- **Result.** False. The Fano plane with a bottom element adjoined is a strongly regular meet semilattice, but two isomorphic three-point ideals (three collinear points and three non-collinear points, each with the bottom) are not related by any automorphism. The same holds for every Desarguesian projective plane PG(2, q).
- **How it is proved.** The collineation group is transitive enough that all of Delsarte's regularity counts and the conditions (r1) and (r2) hold. An automorphism would have to send the line through three collinear points to a common upper bound of three non-collinear points, and there is none.
- **Lean.** Complete for the Fano plane on its 15 elements, with the paper's definitions. The general PG(2, q) statement is by hand.
- **Earlier claims.** None found. M. V. P. Spreafico's 2016 UNICAMP thesis on the ideal-extension property could not be read.

### 178. Three open cases of toric surface codes over F8 are monomially equivalent
Folder: [toric-codes-f8-monomial-equivalence](toric-codes-f8-monomial-equivalence) · [Write-up](toric-codes-f8-monomial-equivalence/writeup.md)

- **Question.** Luo, Yau, Zhang and Zuo (Finite Fields Appl. 2015, [arXiv:1402.0060](https://arxiv.org/abs/1402.0060)) left open whether two toric surface codes of dimension 6 over F₈ are monomially equivalent and conjectured that they are (Conjecture 1.1). The dimension-7 classification ([arXiv:2009.09821](https://arxiv.org/abs/2009.09821), Involve 2021) left two more pairs open over F₈, and Hussain, Luo, Yau, Zhang and Zuo (Comm. Anal. Geom. 2020) conjectured both to be equivalent.
- **Result.** All three pairs are monomially equivalent over F₈. This proves Conjecture 1.1 of the 2015 paper and parts (1) and (2) of Conjecture 1.1 of the 2020 paper. Part (3), over F₂₉, had already been refuted in the 2021 paper.
- **How it is proved.** On the torus a monomial depends only on its exponent modulo q − 1, so an affine map p ↦ Ap + s modulo 7, with A invertible modulo 7, gives a monomial equivalence. Such a map relates each pair.
- **Lean.** Complete: the general theorem for any finite field and the three pairs for every field with 8 elements.
- **Earlier claims.** None found. The idea that exponents matter only modulo q − 1 is elementary and is used, for example, in Ruano's work on generalized toric codes.

### 180. Optimal Kamada–Kawai layouts: the 2D conjecture fails in every dimension, and the diameter is below 18D
Folder: [kamada-kawai-optimal-layout-diameter](kamada-kawai-optimal-layout-diameter) · [Write-up](kamada-kawai-optimal-layout-diameter/writeup.md)

- **Question.** Demaine, Hesterberg, Koehler, Lynch and Urschel (ICML 2021, [arXiv:2109.11505](https://arxiv.org/abs/2109.11505)) proved that every layout minimizing the Kamada–Kawai objective of a graph of diameter D has diameter O(D log log D) (Lemma 5), and conjectured that it is always at most 2D. Urschel's 2021 MIT thesis repeats both.
- **Result.** The conjecture is false in every dimension: for each r ≥ 1 some graph has every optimal layout in ℝ^r wider than 2D (on the line, about 2.06D in the limit, 3% over 2D). In the other direction, every optimal layout in every dimension has diameter below 18D, for any dissimilarities bounded by D, so the right order is D. The best constant in each dimension, above 2 and at most 18, is open.
- **How it is proved.** The counterexample is a king's graph with two huge cliques of twins at distance 0.995D. They act as a rigid stick, and two light vertices are pulled to opposite sides of it, beyond 2D apart. In dimension r ≥ 2 a small frame of heavy cliques near two antipodal points plays the same role, and a first-order expansion shows the light vertices settle slightly more than 2D apart. The upper bound projects onto a direction and lowers the high points by geometrically shrinking steps, using optimality to compare gains and losses.
- **Lean.** Complete: both theorems in every dimension, with the paper's objective and graph distance, plus the existence of optimal layouts.
- **Earlier claims.** None found.

### 189. Random Fourier features need far fewer samples on bounded data than conjectured
Folder: [random-fourier-features-bounded-data](random-fourier-features-bounded-data) · [Write-up](random-fourier-features-bounded-data/writeup.md)

- **Question.** H. Avron, M. Kapralov, C. Musco, C. Musco, A. Velingker and A. Zandieh, *Random Fourier Features for Kernel Ridge Regression: Approximation Bounds and Statistical Guarantees*, ICML 2017, [arXiv 1804.09893](https://arxiv.org/abs/1804.09893). With N = n/λ, about N log N classical random Fourier features always give a spectral approximation of K + λI for the Gaussian kernel, and about N are needed for some data whose radius grows with N. Section 5 conjectures that "the upper bound is tight even for bounded domains."
- **Result.** False. For fixed dimension, radius, accuracy and failure probability the number of features needed grows as exp(Θ(log N / log log N)): smaller than every power N^ε, larger than every power of log N. The paper's own lower bound, for growing radius, is unaffected.
- **How it is proved.** Upper bound: the forms S\_A = Σ b̄\_a b\_c e^{A⟨x\_a, x\_c⟩} interpolate between the kernel form (A = 1) and a crude bound (A = 8^m); writing each sample |f\_α(η)|² as a Gaussian average of an entire function bounds the leverage of every frequency, and a second-moment bound with Markov's inequality finishes. Lower bound: k + 1 evenly spaced points with k-th finite-difference weights; the true form is carried by frequencies near √(2k), which s ≤ e^{k/16}/4 samples miss with probability ½, and k is of order log N / log log N.
- **Lean.** Complete (`RFF.few_features`, `RFF.conjecture_false`, `RFF.upper_rate`, `RFF.lower_core`, `RFF.lower_rate`); standard axioms.
- **Earlier claims.** None found. Erdélyi, Musco and Musco (2020) remove the radius dependence with modified features but give no bound for classical features on bounded data; Li, Ton, Oglic and Sejdinovic (JMLR 2021) bound plain features through the effective dimension. Searched: both arXiv versions of the source, all 215 citing papers by title and about 45 in full text (every one from the last six months included), later work by the authors, GitHub code and issues, Zenodo, indexes of AI-written preprints and results.

### 190. SINR minimum principle holds exactly when α ≥ d − 2
Folder: [sinr-minimum-principle-dimension](sinr-minimum-principle-dimension) · [Write-up](sinr-minimum-principle-dimension/writeup.md)

- **Question.** E. Kantor, Z. Lotker, M. Parter and D. Peleg, *The Minimum Principle of SINR: A Useful Discretization Tool for Wireless Communication* (FOCS 2015; ACM TALG 19(1), 2023), prove that the SINR function of a network with path-loss exponent α = 2 attains its minimum over a station-free bounded domain only on the boundary (Theorem 3.1, stated for networks in any dimension d), and write: "Extending the result to other α values remains a challenging open problem."
- **Result.** The strong minimum principle holds for every network in R^d with α > d − 2; in the plane this is every α > 0, which answers the open problem for d = 2. For α = 2 and every d ≥ 5 there is a network whose SINR has a strict local minimum in a station-free ball, so Theorem 3.1 as stated is false for d ≥ 5. For every 0 < α < d − 2 there is a network with a strict local minimum; so for α > 0 the principle holds for all networks in R^d exactly when α ≥ d − 2. The same threshold settles the no-free-hole conjecture of Kantor, Lotker, Parter and Peleg (*The topology of wireless communication*, STOC 2011, [arXiv 1103.4566](https://arxiv.org/abs/1103.4566)), stated there for every dimension: reception cells have no station-free holes for every network when α ≥ d − 2, and some network has one for every 0 < α < d − 2 and every threshold. For α = 2 it holds for d ≤ 4 and fails for d ≥ 5.
- **How it is proved.** Inverting space about the station turns 1/SINR into a positive combination of the functions \|y − a\|^(−α), which are strictly subharmonic when α > d − 2, so 1/SINR has no interior maximum. When α < d − 2 they are superharmonic, and 2d interferers placed symmetrically around a point give a strict local maximum of 1/SINR. The paper's averaging lemma is the planar Poisson-kernel identity and fails for d ≥ 3.
- **Lean.** Full for the weak form: `SINRT.weak_iff` proves that for α > 0 the weak principle holds for all networks if and only if α ≥ d − 2, and `SINRT.strong_dichotomy` proves the strong form for α > d − 2 and its failure for α < d − 2, with the paper's definitions of networks, SINR and the two principles, standard axioms. `lean/SINRNoFreeHole.lean` adds the no-free-hole corollary (`noFreeHole_of_ge`, `not_noFreeHole`). Only the strong form at α = d − 2 (harmonic case) is by hand.
- **Earlier claims.** None found. For the no-free-hole conjecture, the 28 works citing the STOC version and the 16 citing the journal version were checked by title; none treats higher dimensions. Searched: GitHub, the citing works, DataCite, indexes of AI-written preprints and results; the journal version's full text could not be opened (its abstract still concerns free-space path loss in the plane).

### 191. Opinion formation games: the price of anarchy of Eulerian graphs is exactly Δ + 1
Folder: [opinion-games-eulerian-poa-above-2](opinion-games-eulerian-poa-above-2) · [Write-up](opinion-games-eulerian-poa-above-2/writeup.md)

- **Question.** D. Bindel, J. Kleinberg and S. Oren, *How bad is forming your own opinion?* (FOCS 2011; Games and Economic Behavior 2015; [arXiv 1203.2973](https://arxiv.org/abs/1203.2973)), prove that in the opinion formation game on an unweighted Eulerian digraph of maximum degree Δ the price of anarchy is at most Δ + 1, and write: "For general Eulerian graphs we leave open the question of whether the bound of Δ + 1 is a tight bound or not. Indeed, it is an intriguing open question whether there exists a Eulerian graph with PoA greater than 2."
- **Result.** The bound is exact for every Δ: the blow-up of a long directed cycle, with each vertex replaced by d copies and all arcs between consecutive clusters, is a simple d-regular Eulerian digraph whose price of anarchy tends to d + 1. In particular Eulerian graphs with price of anarchy above 2 exist; an explicit one is the circulant on 28 vertices with arcs i → i + 1 and i → i + 2 (ratio 2.0611).
- **How it is proved.** With opinions constant on clusters, the game reduces to a directed cycle with arc weight d. Writing g\_i = y\_i − y\_{i+1} for the equilibrium differences, the equilibrium cost is (d² + d)Σg\_i², while choosing every opinion equal to its internal opinion costs d[Σg\_i² + d(d + 1)Σ(g\_i − g\_{i+1})²]; slowly varying g makes the ratio tend to d + 1.
- **Lean.** Complete: `exactly_delta_plus_one` (the upper bound `poa_le`, re-proved with credit to the authors, and the matching family `tight`) with the paper's cost, social cost and Nash equilibrium, and `BKO.poa_gt_two` for the 28-vertex example in exact arithmetic; standard axioms.
- **Earlier claims.** None found. The journal version still lists both questions as open; Chen, Chen and Lu ([arXiv 1602.02527](https://arxiv.org/abs/1602.02527)) recover the d + 1 upper bound for d-regular Eulerian graphs without settling tightness. Searched: the 121 citing works on arXiv in full text, GitHub, DataCite, and indexes of AI-written preprints and results.

### 192. Mixtures of k Plackett–Luce models are identifiable with 2k alternatives
Folder: [plackett-luce-mixture-identifiability](plackett-luce-mixture-identifiability) · [Write-up](plackett-luce-mixture-identifiability/writeup.md)

- **Question.** Zhao, Piech and Xia (ICML 2016, [arXiv:1603.07323](https://arxiv.org/abs/1603.07323)) proved that mixtures of k Plackett–Luce models over m alternatives are not identifiable when m ≤ 2k − 1, and that mixtures of two are identifiable when m ≥ 4. They conjectured that m ≥ 2k suffices for every k. Later papers by the same group (NeurIPS 2019, IJCAI 2022) still list k ≥ 3 as open.
- **Result.** True for every k. Any at most m different Plackett–Luce distributions over m alternatives are linearly independent, so k-mixtures are identifiable exactly when m ≥ 2k.
- **How it is proved.** Induction on m. Removing one item from a linear relation gives two relations on the smaller set; together they force every parameter to have a "partner" for each item that agrees with it after that item is removed, and a short counting argument shows there are not enough parameters for that.
- **Lean.** Complete: linear independence, the conjecture with the paper's definition of identifiability, the form allowing shared components, and the exact condition 2k ≤ m.
- **Earlier claims.** None found. Related: generic identifiability for two components (Zhang–Zhang–Loh–Liang 2022) and identifiability with extra alternatives of distinct scores (MoPLEx, 2026). Zhao's 2020 dissertation could not be read.

### 207. LexCycle is not polynomially bounded on connected cocomparability graphs, and the Dusart–Habib conjecture is false

Folder: [dusart-habib-lexcycle-cocomparability-counterexample](dusart-habib-lexcycle-cocomparability-counterexample) · [Write-up](dusart-habib-lexcycle-cocomparability-counterexample/writeup.md)

- **Question.** Dusart and Habib conjectured that on every cocomparability graph, repeated LexBFS⁺ sweeps, each breaking ties by the previous ordering, end in a cycle of length 2 (σᵢ = σᵢ₊₂ for large i). It is Conjecture 1.2 in Charbit, Habib, Mouatadid and Naserasr, "A new graph parameter to measure linearity" (arXiv 1702.02133; J. Graph Theory 2023). The same paper asks whether LexCycle is bounded by a function of the asteroidal number, notes that it has no AT-free graph with LexCycle above 2, and suggests that LexCycle may not be polynomially bounded.
- **Result.** False, and in a strong form. For every k ≥ 3 the graph G\_k (four cliques indexed by ℤ\_k plus two vertices) is a connected cocomparability graph on 4k + 2 vertices, and the sweeps from one of its cocomparability orderings return after exactly 4k steps and not before. Joining copies of the G\_k to a universal vertex keeps the graph a connected cocomparability graph and multiplies the periods: for every d there is such a graph on n vertices whose sweep period exceeds n^d. So LexCycle is not bounded by any polynomial, nor by any function of the asteroidal number (cocomparability graphs are AT-free). Using the primes gives the sharper rate exp((1/2 − o(1))·√(n ln n)). A 10-vertex cocomparability graph (graph6 I?otTalMw) already cycles with period 4 from every start.
- **How it is proved.** A pairwise criterion characterises LexBFS⁺ outputs. With orderings S(x) that list each clique by circular distance to a point x, one sweep maps S(x) to an explicit R(x) and the next maps R(x) to S(x − 1/2), so the sweeps rotate through 2k distinct orderings. LexBFS⁺ restricted to a module is LexBFS⁺ of the module, so in the joined graph every period is divisible by each 4k; with k = 3, …, 2r it is divisible by the central binomial coefficient C(2r, r), which outgrows every polynomial in the O(r²) vertices.
- **Lean.** [LexCycleSuperpoly.lean](dusart-habib-lexcycle-cocomparability-counterexample/lean/LexCycleSuperpoly.lean): `CocompLex.lexcycle_family` (for every k ≥ 3, G\_k is connected, the start is a cocomparability ordering and a permutation of the vertices, and its least sweep period is exactly 4k), `CocompLex.lexcycle_unbounded`, the module lemma `CocompLex.transfer_iter`, `CocompLex.lexcycle_superpoly` (primes: period divisible by 4·∏p), `CocompLex.lexcycle_centralBinom` and `CocompLex.lexcycle_not_polynomial` (for every d, every eventual period exceeds n^d). The LexBFS⁺ definitions are copied verbatim from `lean/CocompLexCycle.lean`, which proves the 10-vertex example (`CocompLex.dusart_habib_fails`). `lean/LongCycles.lean` proves examples with every even period from 4 to 24 and with period 90. Standard axioms only. The generated part of the family proof comes from the scripts in `lean-generator/`. Not in Lean: the prime-number estimate behind the rate exp((1/2 − o(1))·√(n ln n)) (`lcm.md`), and the enumeration and minimality facts for the 10-vertex graph (by computer).
- **Earlier claims.** None found, for the counterexample or for unboundedness. Xu and Gao (2020) still treat the conjecture as open. Not read: Dusart–Habib's own 2017 paper, the typeset journal text, the theses of Dusart, Mouatadid and Mamcarz, and Charbit's habilitation. For trees, where the conjecture is true, and split graphs, where it fails, see [result 217](#217-lexbfs-sweeps-on-trees-and-split-graphs-two-questions-of-charbit-habib-mouatadid-and-naserasr).

### 217. LexBFS⁺ sweeps on trees and split graphs: two questions of Charbit, Habib, Mouatadid and Naserasr

Folder: [lexbfs-plus-trees-and-split-graphs](lexbfs-plus-trees-and-split-graphs) · [Write-up](lexbfs-plus-trees-and-split-graphs/writeup.md)

- **Question.** Charbit, Habib, Mouatadid and Naserasr, "A new graph parameter to measure linearity" (arXiv 1702.02133; J. Graph Theory 2023), study repeated LexBFS⁺ sweeps σ\_{i+1} = LexBFS⁺(σ\_i) and conjecture that they end in a cycle of length 2. The final version asks: "Outside cocomparability graphs, we wonder if the conjecture holds for split graphs as well. And, although we haven't been able to prove the conjecture for trees, we strongly believe that it holds for trees". Companion of [result 207](#207-lexcycle-is-not-polynomially-bounded-on-connected-cocomparability-graphs-and-the-dusarthabib-conjecture-is-false), which refutes the conjecture on cocomparability graphs.
- **Result.** Trees: yes. From any starting ordering σ₅ = σ₃, so σ\_{i+2} = σ\_i for every i ≥ 3; the index 3 cannot be lowered, since σ₄ ≠ σ₂ on a 6-vertex tree. Split graphs: no, and LexCycle is not even bounded. For every k ≥ 16 a connected split graph S\_k on 3k vertices (a k-clique and 2k independent vertices, each attached to clique vertices at fixed offsets mod k) has sweeps that, from an explicit start, are periodic with least period exactly 4k. The smallest example found is a 12-vertex split graph with a 3-cycle.
- **How it is proved.** On a tree, LexBFS⁺ is a BFS from the last vertex of the previous ordering, with each vertex's children in the reverse of their previous order. By Jordan's 1869 lemma, the roots settle on the two ends of a diametral path by the third sweep, and tracking how the child orders flip gives σ₅ = σ₃. For S\_k, four explicit orderings satisfy a pairwise criterion that characterises one LexBFS⁺ sweep; deleting one index from each long run carries the criterion from k to k + 1 once k ≥ 69, the cases 16 ≤ k ≤ 69 are checked directly, and the index shift is an automorphism that gives the period 4k. Exhaustive search finds only 2-cycles on split graphs with up to 7 vertices.
- **Lean.** [LexBFSTrees.lean](lexbfs-plus-trees-and-split-graphs/lean/LexBFSTrees.lean): `CocompLex.tree_lexBFSplus` (σ₅ = σ₃ for every tree and every starting ordering) and `CocompLex.sharp_tree_counterexample`. [LexBFSSplitFamily.lean](lexbfs-plus-trees-and-split-graphs/lean/LexBFSSplitFamily.lean): `SplitFam.split_family` (for every k ≥ 16, S\_k is a connected split graph and the sweeps from the start return to it exactly when 4k divides the number of sweeps). [LexBFSSplit3.lean](lexbfs-plus-trees-and-split-graphs/lean/LexBFSSplit3.lean): `CocompLex.split_period3`, `split_distinct`, `split_connected`, `split_clique`, `split_indep`. Standard axioms only, no `native_decide`.
- **Earlier claims.** The authors' arXiv v1 (2017), Theorem 8, claims σ₄ = σ₂ for every sequence of BFS⁺ orderings on a tree, which the 6-vertex example refutes as stated. The 2017 conference version lists trees among the classes with LexCycle = 2. v4 (2021) keeps only the existence of one good start, and v5 (2022) says the tree case is unproved. Xu and Gao (DMTCS 2020) cite it as proved. For split graphs, nothing was found. Not read: the theses of Mouatadid and Dusart, Charbit's habilitation and the typeset journal text.

### 232. Tolerance Schelling games on regular graphs need not have an equilibrium

Folder: [tolerance-schelling-regular-no-equilibrium](tolerance-schelling-regular-no-equilibrium) · [Write-up](tolerance-schelling-regular-no-equilibrium/writeup.md)

- **Question.** Kanellopoulos, Kyropoulou and Voudouris, *Not all strangers are the same: the impact of tolerance in Schelling games* (arXiv 2105.02699; MFCS 2022; TCS 2023), ask whether equilibria always exist on grids and regular graphs for every tolerance vector, and say they believe so.
- **Result.** No for regular graphs. A 6-regular connected graph on 10 vertices, with three types of two agents each and four empty vertices, has no equilibrium for every tolerance vector [1, t1, t2] with 1 + t2 < 2t1 and t1 < 1 (for example [1, 2/3, 0]). Grids stay open.
- **How it is proved.** An exhaustive search over connected regular graphs on 7 to 12 vertices found the graph. For each of the 18,900 placements, a listed jump is checked to be improving for the whole region of tolerance vectors at once, through an integer certificate.
- **Lean.** [Tol.lean](tolerance-schelling-regular-no-equilibrium/lean/Tol.lean) (`TolSG.no_equilibrium`, `TolSG.regular`, `TolSG.connected`, `TolSG.region_ok`), by `decide +kernel` and a general soundness lemma. Standard axioms only.
- **Earlier claims.** None found.

### 233. Swap Schelling games: stable placements are guaranteed exactly when τ ≤ 1/2

Folder: [swap-schelling-threshold-half](swap-schelling-threshold-half) · [Write-up](swap-schelling-threshold-half/writeup.md)

- **Question.** Chauhan, Lenzner and Molitor (arXiv 1806.08713, SAGT 2018) conjectured that stable placements exist in every variant of their Schelling games, and state in Theorem 8 that they exist for two swap variants at every τ. Echzell et al. (arXiv 1907.07513, WINE 2019) conjectured that equilibria can fail wherever they built improving-response cycles (τ > 1/2). Agarwal et al. (AIJ 2021, footnote 3) first pointed out that Theorem 8 fails, and noted failures for τ in (2/3, 1], so 1/2 < τ ≤ 2/3 was open.
- **Result.** For every even j, a graph on 2j + 6 vertices (a triangle with pendants plus j edges joined to the triangle) has no stable placement with j + 3 agents of each type whenever τ > (j+2)/(2j+3). Hence, in the two-type swap game, stable placements exist on every graph if and only if τ ≤ 1/2. Existence for τ ≤ 1/2 is Chauhan et al.'s potential argument.
- **How it is proved.** A four-case argument gives an improving swap in every placement; the swaps used also work with favourite nodes.
- **Lean.** [Swap.lean](swap-schelling-threshold-half/lean/Swap.lean) (`SwapSch.no_stable`, `SwapSch.no_stable_of_gt_half`, `SwapGen.exists_stable`, `SwapSch.threshold`). Standard axioms only.
- **Earlier claims.** None found for 1/2 < τ ≤ 2/3. Credits: existence for τ ≤ 1/2 (Chauhan et al.); the first correction of Chauhan et al.'s Theorem 8 and non-existence for τ in (2/3, 1] (Agarwal, Elkind, Gan and Voudouris, AAAI 2020; Agarwal et al., AIJ 2021). Jump companion: result 234.

### 234. Jump Schelling games: no stable placement for any τ > 1/2

Folder: [jump-schelling-tolerance-half](jump-schelling-tolerance-half) · [Write-up](jump-schelling-tolerance-half/writeup.md)

- **Question.** Chauhan, Lenzner and Molitor (arXiv 1806.08713, SAGT 2018) conjectured that stable placements exist in every variant of their Schelling games. Agarwal et al. (AIJ 2021, footnote 3) pointed out that this fails for the jump game at τ = 1, and remarked that it fails for every τ in (3/4, 1). Echzell et al. (arXiv 1907.07513) conjectured that equilibria can fail wherever they built improving-response cycles.
- **Result.** The graph K₃,₃ plus three pendant edges (9 vertices), with 4 agents of each type and one empty vertex, has no stable placement for every τ > 1/2, also with favourite nodes. For τ ≤ 1/2 the question stays open. Swap companion: result 233.
- **How it is proved.** In each of the 630 placements some agent with same-type fraction at most 1/2 can raise it by jumping to the empty vertex.
- **Lean.** [Jump.lean](jump-schelling-tolerance-half/lean/Jump.lean) (`JumpSch.no_stable` for every real τ > 1/2, `JumpSch.connected`, `JumpSch.exists_place`), by `decide +kernel`. Standard axioms only.
- **Earlier claims.** None found for 1/2 < τ ≤ 3/4. Credits: non-existence for τ in (3/4, 1] and the first correction of Chauhan et al.'s Theorem 8 (Agarwal, Elkind, Gan, Igarashi, Suksompong and Voudouris, AIJ 2021).

### 235. A planar forbidden minor for the quadruplet LP relaxation

Folder: [sherali-adams-l4-planar-forbidden-minor](sherali-adams-l4-planar-forbidden-minor) · [Write-up](sherali-adams-l4-planar-forbidden-minor/writeup.md)

- **Question.** Rowland, Pacchiano and Weller (AISTATS 2017, Sec. 5.4) showed that the minimal forbidden minors for tightness of the quadruplet (Sherali–Adams level 4) relaxation of binary pairwise models include one besides K5, but could not identify it (their argument assumes P ≠ NP).
- **Result.** S7, the octahedron with one extra vertex on a face (7 vertices, planar, treewidth 4, no K5 minor), is not tight: an exact rational point of L4 has value −11/5 while the integer minimum is −2. So some minimal forbidden minor is planar, differs from K5, and has at most 7 vertices: S7 itself or a minor of one 14-edge graph (that case is open). For every level r, large grids are not tight either, a short consequence of Aboulker, Fiorini, Huynh, Macchia and Seif (arXiv 1806.00541).
- **How it is proved.** An exact rational feasible point of the L4 relaxation with value below the integer optimum.
- **Lean.** [S7NotTight.lean](sherali-adams-l4-planar-forbidden-minor/lean/S7NotTight.lean) (`not_tight`): checks the certificate by `decide +kernel` (Lean core, no Mathlib; axiom `propext` only). Not complete: planarity, treewidth, the absence of a K5 minor and the minor analysis are by hand and computation.
- **Earlier claims.** Related and earlier: an AI-assisted GitHub write-up by Blake Stone (blakestone-x/math, 25 Dec 2026) claims that square grids of side O(t) are not tight at every level t, which already gives a planar member besides K5 without identifying a small one. The explicit 7-vertex graph is new as far as we found.

### 236. Nesterov's method is unstable on switching quadratics once κ > 17.06

Folder: [nesterov-time-varying-quadratics-unstable](nesterov-time-varying-quadratics-unstable) · [Write-up](nesterov-time-varying-quadratics-unstable/writeup.md)

- **Question.** Gibson, Acharya, Parashar, Gaudio and Annaswamy (TMLR 2025, arXiv 2405.13765), Sec. 4.2: "while Nesterov's method does indeed have some stability guarantees for fixed quadratic cost functions ..., we conjecture that those guarantees vanish when the quadratic cost functions vary over time."
- **Result.** True. Run constant-parameter Nesterov (step 1/L, momentum (√κ−1)/(√κ+1)) on f_t(x) = (h_t/2)x², with m steps at h = μ followed by one at h = L, repeated. Every f_t is μ-strongly convex, L-smooth and minimised at 0, yet the period matrix has spectral radius m(1 − 1/√κ)^(m+1), which exceeds 1 for a suitable m exactly when κ > 17.055; it grows like √κ/e.
- **How it is proved.** A closed form for the period matrix of the switching schedule.
- **Lean.** [NesterovSwitch.lean](nesterov-time-varying-quadratics-unstable/lean/NesterovSwitch.lean) (`NesterovSwitch.unbounded`): the actual iteration with μ = 1 and the schedule 1, 1, 1, κ is unbounded for every real κ ≥ 18. Standard axioms only. The range 17.055 < κ < 18, general μ and the growth rate are by hand.
- **Earlier claims.** Closest: Madden, Becker and Dall'Anese (arXiv 2003.02400, JOTA 2021) showed that heavy ball diverges on the period-2 switching schedule for κ ≥ 6, while Nesterov stays stable there. No earlier Nesterov example found; it may be folklore in control.

### 243. Hedonic diversity games: two types of single-peaked preferences do not guarantee a non-empty core

Folder: [hedonic-diversity-core-two-types-empty](hedonic-diversity-core-two-types-empty) · [Write-up](hedonic-diversity-core-two-types-empty/writeup.md)

- **Question.** R. Bredereck, E. Elkind, A. Igarashi, *Hedonic Diversity Games* (AAMAS 2019), arXiv:1903.00303, after Proposition 3.5: "We conjecture that with only two types of single-peaked preferences, the core is non-empty as well."
- **Result.** False, with 10 agents and two single-peaked orders, peaks 7/8 and 4/5. Under the narrower reading "all reds share one order, all blues another", this example does not apply, and that reading stays open.
- **Lean.** [HDG.lean](hedonic-diversity-core-two-types-empty/lean/HDG.lean) (`HDG.core_empty`, plus `singlePeaked_A`, `singlePeaked_B`, `rank_injective`): no partition is core stable; the case check is done by `decide +kernel`. Standard axioms only.
- **Earlier claims.** We found no earlier answer. The 47 OpenAlex citers include Boehmer–Elkind (AAAI 2020) and Ganian et al. (AIJ 2023), which treat other stability notions.

### 245. Modified Schelling games need not have an equilibrium, for any number of types k ≥ 2

Folder: [modified-schelling-no-equilibrium](modified-schelling-no-equilibrium) · [Write-up](modified-schelling-no-equilibrium/writeup.md)

- **Question.** P. Kanellopoulos, M. Kyropoulou, A. A. Voudouris, *Modified Schelling games*, Theoret. Comput. Sci. 880 (2021), arXiv:2005.12149. The utility of an agent is x/(1 + d), where d counts the occupied neighbours and x counts the friends among them. Equilibria exist for k = 1. Their conclusion: "the most interesting and challenging open question is whether equilibria always exist for k ≥ 2."
- **Result.** No, for every k ≥ 2. Take a clique on a hub and m other vertices, and hang a leaf on each non-hub vertex of the clique. With one empty vertex, every type of size 2 or 3, and fewer than m types of size 2, no placement is an equilibrium. For k types use m = k + 1 and type sizes 3, 3, 2, …, 2. For k = 2 that is a 7-vertex graph with 3 + 3 agents.
- **How it is proved.** A case analysis on where the empty vertex is (a leaf, a clique vertex or the hub). In each case some agent gains by jumping to it.
- **Lean.** [ModSchK.lean](modified-schelling-no-equilibrium/lean/ModSchK.lean) (`ModSchK.no_equilibrium`, `ModSchK.no_equilibrium_k`, `ModSchK.exists_place`, `ModSchK.connected`), with the paper's utility as rationals. [ModSch.lean](modified-schelling-no-equilibrium/lean/ModSch.lean) is an independent kernel check of the 7-vertex example. Standard axioms only.
- **Earlier claims.** We found no earlier answer. Equilibria can also fail in the standard Schelling jump games (Agarwal et al.; Elkind et al.), but those use a different utility.

### 256. Network allocation games: a tree with no 1-jump-stable allocation

Folder: [network-allocation-one-jump-trees](network-allocation-one-jump-trees) · [Write-up](network-allocation-one-jump-trees/writeup.md)

- **Question.** Deligkas, Eiben, Schierreich and Voudouris (arXiv 2607.23248, SAGT 2026) show that on trees a 1-jump-stable allocation always exists when every utility is binary (their Theorem 8). Their conclusion asks for a complete dichotomy for 1-jump stability on trees, and says their algorithm does not immediately work for other utility functions.
- **Result.** Binary utilities cannot be replaced by general utilities. On the double star with 8 vertices (two adjacent centres, three leaves on each), 5 agents who share one utility function with u(2) > u(0) > u(1) > u(3) have no 1-jump-stable allocation. Every tree with at most 7 vertices always has one. For single-peaked utilities no failure was found on trees with up to 10 vertices, and that case stays open.
- **How it is proved.** A case check on the numbers of occupied leaves at each centre: in each of the seven cases some agent gains by moving to an adjacent empty vertex.
- **Lean.** `NAG.G_isTree` shows the topology is a tree and `NAG.no_one_jump_stable` shows that every injective allocation of the 5 agents has a profitable 1-jump, for every real utility satisfying the three inequalities. Neighbour counts follow the paper's definition. The finite core is checked by `decide +kernel`.
- **Earlier claims.** We found no earlier proof. The one paper citing the source (on refugee housing) was not read.

### 258. Distance preservation games on a path: "at least" distances can rule out jump stability

Folder: [distance-preservation-path-at-least-jump](distance-preservation-path-at-least-jump) · [Write-up](distance-preservation-path-at-least-jump/writeup.md)

- **Question.** Deligkas, Eiben, Goldsmith, Knop and Schierreich (arXiv 2602.15784) ask in their conclusion whether jump-stable and swap-stable allocations always exist on paths under "at least" and "at most" distance functions.
- **Result.** For jump stability with "at least" distances, no. On the path with 5 vertices, take agents A, B, C where A wants to be at least 3 from B, B at least 3 from C and C at least 3 from A. No allocation is jump stable. The other three cases ("at most" distances, and swap stability with either kind) stay open.
- **How it is proved.** Up to reversing the path and relabelling the agents cyclically there are 10 allocations, and each has an agent who lowers its cost by jumping to an empty vertex.
- **Lean.** `DPG.no_jump_stable` shows that every injective allocation of the three agents on `pathGraph 5` has a profitable jump, with costs measured by Mathlib's graph distance. `DPG.pathGraph_dist` identifies that distance on every path, and the 60 allocations are checked by `decide +kernel`.
- **Earlier claims.** We found no earlier proof. Jump-stable allocations were already known to fail on paths for exact distances with two agents (the paper's own proposition); the question is about "at least" and "at most" distances.

### 263. Weighted-median opinion dynamics with different prejudices need not converge

Folder: [weighted-median-prejudice-no-convergence](weighted-median-prejudice-no-convergence) · [Write-up](weighted-median-prejudice-no-convergence/writeup.md)

- **Question.** Zhang, Liu, Chen and Mei, *Convergence Analysis of Weighted-Median Opinion Dynamics with Prejudice* (arXiv 2408.01899; IEEE TAC 2025), prove convergence when all prejudices are equal and write: "if they have different prejudices the convergence of system (15) is still unknown."
- **Result.** It need not converge. Four agents, two prejudiced with prejudices 0 and 1, two unprejudiced followers: the followers swap opinions forever, although no cohesive set consists of unprejudiced agents only and every self-weight is positive. A second example has W symmetric, doubly stochastic and entrywise positive.
- **How it is proved.** Every weighted median along the cycle is unique, so the cycle holds for every tie rule and every susceptibility of the prejudiced agents.
- **Lean.** `WMed.not_convergent` and `WMed.not_convergent2` (with the weight and cohesive-set checks) are proved for any choice of weighted median at each step. A by-hand proposition (self-weight at least 1/2 for unprejudiced agents gives convergence, via the authors' Theorem 3.1) is not in Lean.
- **Earlier claims.** We found no earlier claim. Without prejudice, oscillation under synchronous updates was already known (Wu–Wang–Hu, ISAICS 2025).

### 265. Garg et al.'s Iterative Local Voting: Model A need not reach the social optimum, but its limits are directional equilibria

Folder: [iterative-local-voting-model-a-not-optimal](iterative-local-voting-model-a-not-optimal) · [Write-up](iterative-local-voting-model-a-not-optimal/writeup.md)

- **Question.** Garg, Kamble, Goel, Marn and Munagala, *Iterative Local Voting for Collective Decision-making in Continuous Spaces* (arXiv 1702.07984; JAIR 64, 2019): Table 1 leaves a "?" for Model A (exact local maximisation) with general dual norms 1/p + 1/q = 1, and Section 3.3 says: "We further conjecture that even under voter Model A, if Algorithm 1 converges, the fixed point is a Directional Equilibrium."
- **Result.** (1) For every p in (1, ∞) other than 2 there is a voter distribution on ℝ² satisfying their conditions C1 to C3 for which Model A converges to the social optimum with probability 0. (2) Almost surely, if Model A iterates converge to an interior point at which almost every voter's utility is strictly differentiable with non-zero gradient, that point is a directional equilibrium. On the boundary the statement can fail even under Model B, as the authors' own formalisation notes.
- **How it is proved.** (1) Three voter clusters are weighted so that the Model B field vanishes at the optimum while the Model A field does not; a martingale argument rules out convergence there. (2) Near a regular point the exact favourite step is close to the normalised gradient, so a non-zero mean direction pushes the process out of every small ball.
- **Lean.** `ILV.modelA_not_optimal`, `ILV.modelA_process_exists` (ILVModelA.lean) and `ILVDE.modelA_DE_random` with its fixed-limit and local forms (ModelADE.lean). Which utilities satisfy the regularity hypothesis (L^p with 1 < p < ∞, weighted Euclidean) is argued by hand.
- **Earlier claims.** We found no earlier claim. The authors' own Lean formalisation of the paper does not treat these two questions.

## Rerunning the checks

**Lean.** Each `.lean` file sits in its result's folder. All of them use Lean and [Mathlib](https://github.com/leanprover-community/mathlib4) v4.36.0, with two exceptions:

- `ore-subcubic-trees/lean/Insertion.lean` and `Counting.lean` use v4.38.0-rc2.
- `toroidal-grid-representation-number/lean/TorusWords.lean`, a separate check of six explicit words, does not need Mathlib: run `lean TorusWords.lean`.

Results 99 to 101, 108, 128 and 129 have several files each. For these, run `lake exe cache get` and `lake build` in the `lean` folder, then `lake env lean Check.lean` (`F114/Check.lean` for result 101). Result 108 takes about ten minutes to build, and result 128 about six. For results 142, 144, 147, 150, 152, 214, 248, 250, 252, 253 and 261, run `lake exe cache get` and `lake build` in the `lean` folder (result 214 needs about 13 GB of memory); for result 216, run `build.sh` in `lean` and in `lean-tame` from a Mathlib checkout, as its first lines explain; for 142 the build prints the axioms used. For the Δ₄(5) part of result 187, do the same in `elkies-conjecture-b-lattice-density/delta-4-5/lean` (about four minutes, mostly the check of the SAT certificate, which is read from that folder). For result 193, `HAP9.lean` and `HAPAll.lean` read `hap9.cnf` and `hap9.lrat` from the current folder, so copy those two files to the folder you run `lake env lean` from; the other files there need nothing extra.

For the single files, in a Mathlib checkout at the matching tag, run `lake exe cache get`, then `lake env lean <path to file>`. Most files take about a minute or less; `LeastUsedDirection.lean` and `FullyBlocked.lean` take about five, and `LexBFSSplitFamily.lean` (result 217) about 35 minutes with up to 14 GB of memory. None of them uses `sorry`, and the axioms used are only `propext`, `Classical.choice` and `Quot.sound`. Most write-ups with a Lean proof end with a "Lean check" section, which says what Lean checks, what is assumed and what is done by hand only.

**Python.** Install the packages with `pip install numpy scipy networkx sympy mpmath python-sat cvxpy healpy ortools`, then run each script from inside its own folder. In `law-stability/scripts`, `scan_short_laws.py` needs a clone of the Equational Theories Project repository: run `python3 scan_short_laws.py <path to equational_theories>`. To reproduce the saved outputs, use `python3 check.py 10` in `binary-tree-patterns-wilf-equivalence` and `python3 check.py 15 80` in `few-inversions-conjecture-15`. In `distance-critical-nonhamiltonian-complement`, the search is `python3 sat_search_diam2_clique.py 13 14`. In `king-graph-representation-number`, `python3 check_certificate.py cert_m*.json` checks the certificates, and `python3 verify.py 5 cert_m14.json` builds the words for one of them up to 5 columns. In `toroidal-grid-representation-number`, run `python3 check_words.py word_*.txt` and `python3 family.py 7 60`. In `fat-hook-billiard-orbits`, run `python3 check.py 8 30`. In `bishop-graph-representation-number`, run `python3 verify.py 10 cert_m4.json`. In `king-permutations-321-baxter`, run `python3 check_formulas.py` and `python3 count_321_king.py 17`. In `crucial-permutations-non-extendable`, run `python3 check_nonextendable.py 4 3`. In `cyclic-consecutive-pattern-avoidability`, run `python3 check_family.py`, or `python3 enumerate_max_avoidable.py 4 8,9,10,11,12,13,14,15,16` for the lists of sets. In `irreducible-bicrucial-lengths`, run `python3 verify_example.py` and `python3 count_irreducible.py 5 4`. In `partition-model-optimality-counterexample`, run `python3 certify_uniform.py` and `python3 certify_small_a.py`. In `centered-fd-advection-counterexample`, run `python3 verify.py` and `python3 exact_m8.py`. In `wilf-vs-cross-equivalence`, run `python3 independent_count.py`, `python3 small_n.py` and `python3 classes.py 6 20`. In `perfect-matching-3-designs-smallest`, run `python3 verify.py d12_c6.json`, and the same for the other two `.json` files. In `riemann-l4-norm-log-half`, run `python3 verify.py`. In `conjugate-hollowization-counterexample`, run `python3 verify.py`. In `commutator-discrepancy-counterexample`, run `python3 verify.py` and `python3 verify_def31.py`. In `healpix-cap-pixel-count-counterexample`, run `python3 verify.py`. In `cigler-catalan-determinants-mod-p`, run `python3 prove_all.py` and `python3 direct_check.py`. In `iga-stiffness-smallest-eigenvalues`, run `python3 verify.py`. In `directed-ising-gibbs`, run `python3 null.py`. In `e-wythoff-conjecture-24-counterexample`, run `python3 check.py 200`. In `grain-correcting-codes-fractional-covering`, run `python3 check_injection.py 13`. In `erasure-correcting-sets-lower-bound`, run `python3 check_bound.py`, `python3 sat6.py 6` and `python3 sat7b.py 6`. In `han-siegel-stopping-redundancy-conjecture`, run `python3 hsr.py 8,6 8,7 9,8` and `python3 swap.py 5,3 6,3 7,3 5,4 6,4 7,4`. In `single-exclusion-number-fixed-k-asymptotics`, run `python3 check.py`, `python3 cyc.py 11 21` and `python3 s.py 5 6 7 8`. In `cyclic-descent-uniqueness`, run `python3 brute_force_maps.py 3,3 0,0` and `python3 survey.py 5 5 10`. In `simultaneous-core-bipartitions-average-size/checks`, run `python3 d.py 16 46`, `python3 d.py 16 47` and `python3 gen.py 14`; the other scripts there need no arguments. In `diagram-matroid-positroid-tutte/checks`, run `python3 s.py 5`, `python3 s2.py 5` and `python3 t.py 5 all`, and compile `c.c` and run it with n as its argument. In `least-used-direction-no-hamiltonian-path`, compile `lud_search.c` and run it with the dimension (up to 10) as its argument. In `boolean-suborders-concept-lattices`, run `python3 small_contexts.py`. In `maximum-trace-dimension-multipliers`, run `python3 small_codes_check.py 2 2 5 2`, where the numbers are q, m, n and k. In `small-fully-blocked-digraphs`, run `python3 check.py`, `python3 fbd_sat.py 12`, where the number is the number of vertices (14 takes over half an hour), and `python3 cayley_counterexample_search.py`. In `square-reduction-out-degree`, compile `outdeg_check.c` and run it with the alphabet size and the largest length, such as `2 18`. In `pure-lcd-even-characteristic`, run `python3 random_check_gf4.py`. In `dots-in-triangles-lp`, run `python3 lp_check.py` and `python3 exact_check.py`. In `dpt-saturation-conjecture-4-12`, run `python3 upper.py`, `python3 lemB.py 6 flip,empty` and `python3 rows2.py 6 3`, and compile `brute.c` and run it with the number of columns (up to 5) as its argument. In `dpt-saturation-conjecture-4-16`, run `python3 check.py`. In `chirotopal-dressian-dimension`, `quiver-a-polynomials-tempered` (which also needs `pip install python-flint`), `horizon-formation-time-closed-collapse`, `hairy-black-hole-mass-photonsphere` and `z-channel-sphere-packing-all-radii`, run `python3 check.py`. In `minimal-kinematics-amplitude-formula`, `minimal-kinematics-planar-basis` and `web-mixing-column-sum-rule`, run `python3 check.py`. In `reznick-tickets-all-finite-sets`, run `python3 check.py`. In `toeplitz-minimax-courtney-sarason`, run `python3 check_base_cases.py` and `python3 check_block_lemma.py`. In `exel-commutator-norm-local-minimum`, run `python3 check.py`, `python3 general_n.py` and `python3 check_general.py`. In `nonreflexive-operator-spaces-minimal-rank-f2/checks`, run `python3 check.py` and `python3 constr.py`. In `lld-hyperplanes-minimal-rank-f2/checks`, run `python3 constr2.py`, `python3 cls.py` and `python3 verify.py sat_example_n2.txt`. In `kunzer-wirsing-eisenstein-coefficients`, run `python3 check.py 3 9 2`. In `tetrahedron-twin-reciprocal-infinite-order/scripts`, run `python3 check.py`. In `nonobtuse-k-faces-obtuse-angle-bound/checks`, run `python3 search.py`. In `walsh-rearrangement-3n-counterexample`, run `python3 check.py`. In `degenerate-tetrahedra-two-to-two/scripts`, run `python3 havel_discriminant.py`. In `terwilliger-leonard-split-generation`, run `python3 check.py 1`. In `hall-lucha-boson-lower-bound-fails`, run `python3 k.py` and `python3 mc.py 3 0`. In `santachiara-schoutens-ground-states/scripts`, run `python3 lst.py 16` (checks Qψ = 0 and Φ(ψ) = −L(L−2)). In `phi-p-amplitude-regions-noncrossing-chords`, run `python3 check.py`. In `inverse-klt-tadpole-contact-terms`, run `python3 check.py`, `python3 check_PL.py` and `python3 check_formula.py`. In `causal-bounds-dual-integrality`, run `python3 check.py`. In `cyclic-convolutional-codes-modified-rook-problem`, run `python3 chain_simulation.py`. In `sparr-matrix-monotone-classes-gaps`, run `python3 check_gaps.py`. In `aks-interpolation-classes-proper-inclusions`, run `python3 check.py` and `python3 osaka_tomiyama_check.py`. In `subdivision-negative-type-theta`, run `python3 check_witness.py` (and the other `check_*.py`, `subdivision_gap.py`, `complete_graphs.py`). In `supremal-negative-type-critical-vector-zero-entry`, run `python3 verify_exact.py`, `python3 sos_certificate.py` and `python3 search_graphs.py`. In `malamud-normal-compression-conditions`, run `python3 check.py`. In `stringy-associahedral-grid-recursion`, `improper-kernels-every-dimension` and `episode-count-log-factor`, run `python3 check.py`. In `fidelity-review-open-entries`, run `python3 check.py` and `python3 identity_check.py`. In `toric-codes-f8-monomial-equivalence`, run `python3 weight_enumerators.py`, `python3 affine_search.py` and `python3 toric_codes_f8.py`. In `johnson-incidence-gap-number-l2`, run `python3 check_formula.py`. In `circle-roundness-example-correction`, run `python3 check_roundness_bruteforce.py 50 20` (τ = 109t, largest p). In `weighted-hamming-cube-negative-type-gap`, run `python3 check_formula.py 1 10`, where the numbers are a random seed and the number of trials. In `p-adic-splitting-probability-third-term`, run `python3 check.py`. In `persistent-characters-determine-tree`, run `python3 check_construction.py 6` and `python3 check_minimum.py 6`. In `upgma-neme-linear-approximation`, run `python3 check.py`. In `sturmian-factor-simplices-congruence`, run `python3 check.py 30 150` (about four minutes). In `neme-safety-radius-tends-to-zero`, run `python3 check.py`. In `rogue-taxa-robinson-foulds/scripts`, run `python3 check_ties.py 7 3`, `python3 check_split_lemma.py` and `python3 check_paper_example.py`. In `iterated-regret-minimization-rounds`, run `python3 two_player_family_check.py`, and compile `round_search.c` and run it with the two numbers of strategies, the range of payoffs, the number of trials, a random seed and the number of rounds to stop at, such as `3 3 9 1000000 1 4`. In `tree-euler-number-path-minimum`, run `python3 all_trees_check.py 14`. In `restricted-involutions-layered-symmetry`, run `python3 formula_vs_bruteforce.py 12` and `python3 symmetry_bruteforce.py`. In `schroder-permutations-wilf-equivalence`, run `python3 check_bijection.py 4 4 7`, where the numbers are m, k and the largest n. In `tree-chromatic-connector-positivity`, run `python3 formula_check.py 6` and `python3 positivity_integrality_check.py 10`. In `graphical-arrangement-q-factorization-counterexample`, run `python3 verify_examples.py`. In `acyclic-orientations-join-conjecture-counterexample/scripts`, run `python3 deletion_contraction_check.py`. In `knodel-domination-conjecture-counterexample/scripts`, run `python3 exact_domination_cpsat.py 6 80`. In `edge-dimension-fractional-question-3-11/scripts`, run `python3 exact_lp_check.py 'H?ABeI{'`. In `ehrhart-roots-successive-minima-squares/scripts`, run `python3 check_exact.py "[[1,0,0],[0,1,0],[1,1,9]]"` and `python3 check_family.py`. In `elkies-conjecture-b-lattice-density/scripts`, run `python3 check.py` and `python3 check_delta3.py`; in `kashiwabara-bipartite-hap-counterexample/scripts`, run `python3 v.py` and `python3 check_6_9.py`; in `eulerian-recurrent-length-k15/scripts`, run `python3 verify.py k15.txt`, and `python3 blocksat.py 15 12 5 | python3 chk.py` for a fresh circuit; in `elkies-conjecture-b-lattice-density/delta-4-5/scripts`, run `python3 check_lower.py`, `python3 box_sat.py 6 4 3` (prints False) and `python3 gen_lrat.py 6 0` (writes the formula and the certificate). In `witten-extremal-theories-monster-symmetry/scripts`, run `python3 check.py`, `python3 positivity.py`, `python3 series_super.py`, `python3 scan_super.py` and `python3 anomalous.py`; `characters.g` runs in [GAP](https://www.gap-system.org/) with the character table library. In `random-fourier-features-bounded-data/scripts`, run `python3 check.py` (a few minutes). In `sinr-minimum-principle-dimension/scripts`, run `python3 numeric_check.py`. In `opinion-games-eulerian-poa-above-2/scripts`, run `python3 poa.py`. In `plackett-luce-mixture-identifiability/scripts`, run `python3 check.py`. In `burstein-pattern-variance-inequalities`, run `python3 check.py`. In `swanepoel-kusner-equilateral-d5`, run `python3 check.py`. In `steingrimsson-coloring-complex-isomorphism`, run `python3 check.py`, `python3 check_steps12.py` and `python3 check_step3.py`. In `cubic-petersen-minor-free-not-b-factorizable/scripts`, run `python3 verify.py`. In `mingo-nica-multiannulus-conjugation/scripts`, run `python3 check_fixed_order.py` and `python3 check_all_orders.py`. In `even-symmetric-dodecics-q3-q4/scripts`, run `python3 check.py`. In `dusart-habib-lexcycle-cocomparability-counterexample/scripts`, run `python3 chk10.py 'I?otTalMw'` (prints the 4-cycle and that each ordering is umbrella-free). In `semidistributive-trim-lattice-no-sb-labelling/scripts`, run `python3 verify.py` and `python3 sb2p.py`. In `heitzig-nearest-neighbour-3space/scripts`, run `python3 check.py`. In `additive-posets-not-plain-no-rank/scripts`, run `python3 chk2.py` and `python3 lp.py`. In `pattern-avoiding-word-representable-six-vertices/scripts`, run `python3 wenum.py 6 132` and `python3 wenum.py 6 123` (needs networkx). In `twisted-identities-tree-not-graded/scripts`, run `python3 ex.py 12`, `python3 tw.py` and `python3 t2.py 14`. In `full-flag-johnson-second-eigenvalue/scripts`, run `python3 table.py` (spectra for r = n − 1, n ≤ 7), `python3 p2.py 8` (and 9, 10) and `python3 ev.py`. In `feliu-wiuf-cascade-instability/scripts`, run `python3 tamefull.py` and `python3 full.py`; in `feliu-wiuf-cascade-instability/scripts/hopf`, run `python3 liu.py` and `python3 cert.py`. In `lexbfs-plus-trees-and-split-graphs/scripts-trees`, run `python3 exh.py` and `python3 sharp.py`; in `lexbfs-plus-trees-and-split-graphs/scripts-split`, run `python3 ver2.py`, `python3 ver14.py` and `python3 cocomp.py`; in `lexbfs-plus-trees-and-split-graphs/split-family`, run `python3 fam.py 16`. In `refined-spectrum-complements-not-cospectral/scripts`, run `python3 search_atlas.py` and `python3 find_similarity.py`; `python3 search_geng.py 7` needs nauty's `geng`. In `hypercube-q6-group-distance-antimagic/scripts`, run `python3 check.py`. In `sepr-sign-pattern-minimal-counterexample/scripts`, run `python3 check.py`. In `skew-toeplitz-band-determinant-conjecture/scripts`, run `python3 check_proof_facts.py` and `python3 kernel_shifts.py 120 2`. In `knuth-whirlpool-hamiltonian-count/scripts`, run `python3 gf.py 3` (and 2 or 4), and compile `h.c` and run it with the numbers of rows and columns, such as `3 10`. In `symmetric-toeplitz-band-odd-k/scripts`, `verify.py` takes about 8 minutes. In `knuth-fibonacci-matchings-extremes/scripts`, `fm2.py` takes n as its argument (for example `python3 fm2.py 7`), and `lev.c` and `mx.c` are compiled with `gcc -O2`. In `m-tamari-bounced-strip-decomposition`, run `python3 scripts/check_zeta.py 2 5` (the numbers are m and n) and `python3 scripts/check_rotation_vs_brackets.py`. In `germ-order-winner-exists`, run `python3 scripts/bw.py 2,4,7` (the forbidden distances, separated by commas). In `tolerance-schelling-regular-no-equilibrium`, run `python3 scripts/tolver.py` (rechecks [1, 2/3, 0] with exact fractions). In `swap-schelling-threshold-half`, run `python3 scripts/fam.py` to generate the graphs and compile `scripts/sw.c` to check every placement for an improving swap. In `jump-schelling-tolerance-half`, run `python3 scripts/jcert.py` to regenerate the certificate and compile `scripts/jp.c` to check every placement of a graph. In `sherali-adams-l4-planar-forbidden-minor`, run `python3 scripts/cert7.py` (rechecks the certificate in exact arithmetic). In `knuth-leaper-diameter-notes`, compile `scripts/diam.c` for the exact diameters, and run `python3 scripts/check_lower_pair.py`. In `closed-epigraph-not-bertsekas`, run `python3 scripts/check.py`. In `knuth-signed-skeletons-c3`, run `geng -c -d3 -D3 n | python3 scripts/check_faces.py n o` and `python3 scripts/exact/runall.py`. In `shadow-douglas-rachford-step-size-sharp`, run `python3 scripts/check.py`. In `hedonic-diversity-core-two-types-empty`, compile `scripts/hc.c` (search) and run `python3 scripts/ver.py`. In `low-discrepancy-gap-condition-counterexample`, run `python3 scripts/win.py 11 2 4 5` and `python3 scripts/gap.py 2/11 4/11 5/11`. In `modified-schelling-no-equilibrium`, run `python3 scripts/chk.py` and `python3 scripts/fam.py`; compile `scripts/ne.c` for the exhaustive search over small connected graphs. `nath-paul-distance-laplacian/check.py` also needs `nauty-gentreeg` from [nauty](https://pallini.di.uniroma1.it/), `sandpile-cycle-of-cliques/check.gp` runs in [PARI/GP](https://pari.math.u-bordeaux.fr/), and the two C++ programs in `ore-subcubic-trees`, the scripts in `k4-subdivisions-wheel-counterexample` and `check_sum.py` in `nested-chromatic-number-complement` read graphs produced by nauty's `geng`. `network-allocation-one-jump-trees/scripts/s.py` needs the `python-sat` package. `distance-preservation-path-at-least-jump/scripts/dpg.c` is a C program (compile with `cc -O2`).

## Open to collaborating

Collaborators are welcome, especially for:

- **Checking proofs.** If you work in one of these areas, comments and corrections on any of the write-ups would help.
- **Lean proofs.** Seventeen results do not have a complete Lean proof yet: 2, 15, 33, 56, 58, 72, 98, 161, 162, 173, 176, 188, 235, 239, 241, 262 and 266. Their sections say what is missing. For the others, checking that the formal statements match the original questions would help.
- **New problems.** Suggestions of open questions that look approachable.

To get in touch, open an issue in this repository and say which result or problem it is about.

## Credit

Part 0 of `elkies-conjecture-b-lattice-density/lean/ElkiesConjectureB.lean` (result 187) is a copy of Mathlib's `Archive/Sensitivity.lean` by Reid Barton, Johan Commelin, Jesse Michael Han, Chris Hughes, Robert Y. Lewis and Patrick Massot, released under the Apache License 2.0, with its notice kept. The definitions and the statement of result 3 in `AlgebraicConnectivity.lean` come from [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures), which is released under the Apache License 2.0. The definitions and statements of results 119 to 122 are copied from PaperLib in [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), and some of those of result 122 from [TauCeti](https://github.com/TauCetiProject/TauCeti), both under the same license. The questions and conjectures belong to the authors cited above, who have not been involved in or endorsed this work.
