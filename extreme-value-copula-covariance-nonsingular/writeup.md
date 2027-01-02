# The log-covariance matrix of an extreme-value copula is singular only when two margins are comonotone

**AI-assisted proof (Claude)**

## The question

Gudendorf and Segers, *Nonparametric estimation of an extreme-value copula in arbitrary dimensions*, J. Multivariate Anal. 102 (2011) 37–47, arXiv:0910.0845 (only one arXiv version). Their regression estimator of the Pickands function needs the matrix

  Σ = Cov( −log Y\_1, …, −log Y\_p ),   Y\_j = −log F\_j(X\_j) (unit exponential),

to be non-singular (Theorems 4.1 and 4.2, eq. (E:Sigma)). Remark "Non-singularity assumption" in the paper says:

> In the bivariate case, the assumption that the covariance matrix Σ is non-singular is equivalent to the assumption that the copula C is not the comonotone copula [Segers 2007]. We conjecture that in the general multivariate case, a necessary and sufficient condition for Σ to be non-singular is that none of the bivariate margins of C is equal to the comonotone copula.

## Result

**Theorem.** Let C be a p-variate extreme-value copula. Call i ∼ j when the (i, j) margin of C is the comonotone copula M (equivalently Y\_i = Y\_j a.s.); this is an equivalence relation. Then

  ker Σ = { a ∈ ℝ^p : Σ\_{j ∈ E} a\_j = 0 for every class E of ∼ }.

In particular Σ is non-singular if and only if no bivariate margin of C equals M. The conjecture is true.

## Proof

Put Z\_j = 1/Y\_j and X = log Z = −log Y, so Σ = Cov(X). Z has unit Fréchet margins and is max-stable. By de Haan's spectral representation, Z has the law of (max\_i P\_i W\_{ij})\_j, where Σ\_i δ\_(P\_i, W\_i) is a Poisson process on (0, ∞) × Δ with intensity r^{−2} dr H(dw). Here Δ = {w ≥ 0 : Σ w\_j = 1} and H is a finite measure with ∫ w\_j H(dw) = 1 for every j.

**Easy direction.** If a sums to zero on every class, then a·X = Σ\_E (Σ\_{j∈E} a\_j) X\_E = 0, because X is constant on each class.

**Main direction.** Let a ∈ ker Σ. Then a·X = c almost surely, so a·x = c on the support S of the law of X.

*Step 1 (points of S).* Take distinct w^1, …, w^K ∈ supp H such that every coordinate j has some w^k\_j > 0. Put y\_{jk} = log w^k\_j ∈ [−∞, ∞). Then for every t ∈ ℝ^K the point x(t) = (max\_k (t\_k + y\_{jk}))\_j lies in S.

Here is why. Fix ε > 0 and pick δ with log δ < min\_j x\_j(t) − 1 and δ < e^{t\_k − ε} for every k, so that the boxes below lie in {r > δ}. Take disjoint neighbourhoods U\_k of w^k such that two things hold on U\_k:
- |log w\_j − y\_{jk}| < ε wherever w^k\_j > 0;
- log w\_j + t\_k < min x(t) − 1 wherever w^k\_j = 0.

Consider the event that each box (e^{t\_k − ε}, e^{t\_k + ε}) × U\_k holds exactly one Poisson point, and that no other point has P\_i > δ. The intensity is finite on {r > δ}, and each box has positive intensity because w^k ∈ supp H, so this event (a product of independent Poisson events on disjoint sets) has positive probability. On it, every other point gives P\_i W\_{ij} ≤ δ, so |X\_j − x\_j(t)| ≤ 2ε for all j.

Hence F(t) := Σ\_j a\_j max\_k (t\_k + y\_{jk}) = c for all t ∈ ℝ^K.

*Step 2 (tropical lemma).* Call rows j and j′ of y equivalent when y\_j − y\_{j′} is a constant vector (so they also share the −∞ pattern). **If F is constant, then a sums to zero on every equivalence class of rows.**

(i) Rows with at least two finite entries. Fix a class and two columns k ≠ l in which its rows are finite; the class is read off from this one fixed pair (k, l) and take the distributional mixed derivative ∂\_k ∂\_l F = 0.
- If y\_{jk} or y\_{jl} is −∞, row j's term does not depend on t\_k (or on t\_l), so it contributes nothing for this pair.
- Otherwise ∂\_k of the row's term is the indicator that k is the unique maximiser. As t\_l increases this indicator drops to 0 on the wall t\_l = t\_k + d\_j, where d\_j = y\_{jk} − y\_{jl}. So ∂\_l ∂\_k gives minus Lebesgue measure in the coordinates (t\_m)\_{m≠l}, carried on that hyperplane and restricted to the generalised orthant O\_j = { t\_m − t\_k ≤ y\_{jk} − y\_{jm} for all m ∉ {k, l} }. There is no constraint where y\_{jm} = −∞.

Measures on different hyperplanes are mutually singular. So for each value d we get Σ\_{j : d\_j = d} a\_j 1\_{O\_j} = 0 almost everywhere, as functions of s\_m = t\_m − t\_k.

Indicators of distinct generalised lower orthants {s\_m ≤ b\_m, m ∈ M} are linearly independent. To see this, take an orthant O that is maximal under inclusion among those with a nonzero coefficient. Set s\_m = b\_m − η for m ∈ M, with η small, and set s\_m very large for m ∉ M. This point, together with a neighbourhood of it, lies in O and in no other orthant that fails to contain O. So O's coefficient is 0; then induct.

Therefore a sums to zero over the rows sharing (d\_j, corner of O\_j). That pair determines every difference y\_{jm} − y\_{jk}, so it determines the row up to an additive constant. Every class of rows with two or more finite entries therefore has a-sum zero.

(ii) Rows with exactly one finite entry. Rows in a class from (i) contribute a constant, because equivalent rows give the same function up to a constant and their a-sum is zero. What remains is Σ\_j a\_j (t\_{k(j)} + y\_{j k(j)}) ≡ const, summed over the rows whose only finite entry is in column k(j). So for each k, Σ\_{k(j)=k} a\_j = 0, and these rows form one class. ∎

*Step 3 (choice of points).* Suppose i ≁ j. If rows i and j were equivalent over all of supp H, there would be a κ ∈ (0, ∞) with w\_i = κ w\_j on supp H (both sides 0 being allowed pointwise). Then 1 = ∫ w\_i dH = κ ∫ w\_j dH = κ, so κ = 1 and w\_i = w\_j on supp H. That gives Z\_i = Z\_j almost surely, that is i ∼ j, a contradiction.

So some two points of supp H separate rows i and j. Collect such points for every non-comonotone pair, and add one point with w\_j > 0 for each j. On this finite set every equivalence class of rows lies inside a class of ∼. Step 2 says a sums to zero on each row class, hence on each ∼-class. ∎

## Remarks

- For p = 2 this gives back Segers (2007).
- The proof uses only the de Haan representation and elementary facts about piecewise-linear functions (the "tropical" identity in Step 2). It applies to any simple max-stable vector, not only to copulas with a density.
- Consequence for the paper: the non-singularity hypothesis of its Theorems 4.1–4.2 holds exactly when no two of the p variables are almost surely comonotone.

- Numerical check (`check_maxlinear.py`): random max-linear models with p = 5 variables and only K = 3 factors, many weights zero. The smallest Monte Carlo eigenvalue of Σ is between 0.004 and 0.06, so Σ is non-singular even though p > K.

## Status

**Lean: not complete.** The max-linear case (spectral measure H with finitely many atoms) is fully formalised. The general case, which needs Steps 1 and 3 for an arbitrary spectral measure (Poisson processes and the de Haan representation, not in Mathlib), is by hand.

The file is `lean/ExtremeValueCovariance.lean`: Lean 4.36, Mathlib, about 750 lines, no `sorry`, axioms propext, Classical.choice and Quot.sound only.

- `EVC.Rows.class_sum_zero` is Step 2, the tropical lemma, in full generality: rows with arbitrary nonempty supports (entries −∞ allowed). If Σ\_j a\_j max\_{k∈S\_j}(t\_k + y\_jk) is constant on ℝ^K, then a sums to zero on every class of rows that agree up to an additive constant. The proof uses a mixed second difference at a corner point, not distributions.
- `EVC.main`: let X\_j = max\_{k∈S\_j}(G\_k + y\_jk) with Σ\_{k∈S\_j} e^{y\_jk} = 1. Assume the law of G charges every nonempty open set and has square-integrable coordinates. Then the covariance matrix of X has a nonzero kernel vector iff X\_i = X\_j a.s. for some i ≠ j, iff two of the functions coincide.
- `EVC.gumbel_main`: the same with G a vector of independent standard Gumbel variables, defined by density in the file; its second moment and full support are proved there. Then X = log Z for the max-linear max-stable vector Z\_j = max\_k e^{y\_jk} e^{G\_k} with unit Fréchet margins, which is exactly the setting of the paper with finitely many spectral atoms.

## Search for earlier claims (2 Jan 2027)

- No hits in our own results.
- GitHub code search for the arXiv id, for "Gudendorf" "Segers" and for the conjecture's wording "none of the bivariate margins": no claims. README search for "extreme-value copula" / "Gudendorf" and the issue search: no claims. isitsolved/journal: no hits.
- He catalogue (extreme-value copula / comonotone / Pickands topics): nothing relevant.
- DataCite "extreme-value copula" with singular/comonotone, 2026 onward: 0.
- OpenAlex title searches: nothing.
- All 55 OpenAlex citers were listed by title. The 14 with arXiv sources were text-searched for "comonoton" together with "singular"; the only co-occurrences are unrelated (Fuchs et al. TP2, the 2009 survey). The follow-up paper by the same authors (arXiv 1107.2410, JSPI 2012) does not mention the condition.
- Not read: Gudendorf's UCLouvain PhD thesis (we could not access it).
