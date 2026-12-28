# Every finite set is a ticket: Reznick's Conjecture 1

**AI-assisted proof (Claude)**

**Source.** B. Reznick, *Patterns of dependence among powers of polynomials*, arXiv math/0106060 (2001); in *Algorithmic and Quantitative Real Algebraic Geometry*, DIMACS Series vol. 60 (AMS, 2003), doi:10.1090/dimacs/060/09.

**Status.** Proved, in the stronger form that two variables always suffice (binary forms). Complete Lean 4 proof (Mathlib v4.36.0) using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). We found no earlier claim of a proof (searches listed at the end).

## The conjecture

For a family F = {f_1, ..., f_r} of polynomials, its *ticket* is

  T(F) = { m ≥ 1 : f_1^m, ..., f_r^m are linearly dependent }.

Reznick's F(r, n, d) is the set of families of r ≥ 2 pairwise non-proportional forms of degree d ≥ 1 in n ≥ 2 variables over ℂ. Let T be the union over (r, n, d) of all tickets T(F), F ∈ F(r, n, d).

**Conjecture 1 (Reznick).** T consists of all finite subsets of ℕ.

Tickets are always finite (Reznick's Theorem 1 gives m ≤ r² − 2r), so the conjecture says that every finite set of positive integers occurs as a ticket. Reznick remarks that "the rub in proving Conjecture 1 would be trying to ensure that the curve doesn't lie on other Fermat varieties", and he poses as a weaker, "very plausible" question: given finite A and w ∉ A, is there F with A ⊆ T(F) and w ∉ T(F)?

## Theorem

For every finite set A of positive integers there is a family F ∈ F(r, n, d) with T(F) = A. Moreover one can take n = 2: every finite set of positive integers is the ticket of a family of pairwise non-proportional binary forms of a common degree.

## Proof

**Step 1: unions.** Let G and H be families of forms of the same degree D, written in *disjoint* sets of variables y and z. Put them together as one family G ∪ H in the variables (y, z). Then T(G ∪ H) = T(G) ∪ T(H). The reason is that for m ≥ 1 the m-th powers of members of G lie in ℂ[y]_{mD} and those of H lie in ℂ[z]_{mD}. These two spaces meet only in 0, because mD > 0. So a linear relation among all the m-th powers splits into one relation inside G and one inside H. Also, members of G and H are never proportional to each other.

**Step 1′: unions in two variables.** The same works with only one variable t (then homogenized), by shifting. Suppose every member q of every block has deg q ≤ δ, and multiply the members of block i by t^{(δ+1)i}. The m-th power of a shifted member of block i is t^{m(δ+1)i} q^m, with support in [m(δ+1)i, m(δ+1)i + mδ]. For different i these intervals are disjoint, because the gap between consecutive starts is m(δ+1) > mδ. So again a linear relation among all the m-th powers splits into one relation per block. Shifted members of different blocks are never proportional, since their supports are disjoint. Homogenizing everything at one common degree changes neither linear relations nor proportionality, and it turns m-th powers into m-th powers.

So it is enough to build, for each a ≥ 1, a family whose ticket is exactly {a}, all at one common degree D. We also add one family {x^D, y^D} (ticket ∅), which keeps r ≥ 2 and covers A = ∅.

**Step 2: a polynomial R with R^a = 1 + a·y + O(y^{a+1}).** Let R be the degree-a truncation of the binomial series (1 + a·y)^{1/a}:

  R(y) = Σ_{j=0}^{a} C(1/a, j) a^j y^j.

Then R(0) = 1, the y-coefficient of R is 1, and R^a ≡ 1 + a·y (mod y^{a+1}), so [y^k] R^a = 0 for 2 ≤ k ≤ a. Since deg R ≤ a, R^a has degree at most a² and its support lies in

  S_a = {0, 1} ∪ [a+1, a²].

**Step 3: the one-variable family with ticket {a}.** Put P(t) = R(t^a) and take the family

  Q_a = { P } ∪ { t^s : s ∈ S_a },

homogenized at a common degree D ≥ a² (so t ↦ x/y, multiplied by y^D). Homogenizing at degree D commutes with taking m-th powers and does not change linear relations, so we can argue in one variable.

* m = a: P^a = (R^a)(t^a) = Σ_{s∈S_a} [y^s]R^a · (t^s)^a. This is a nontrivial linear relation (P has coefficient 1), so a ∈ T(Q_a).
* m ≠ a, m ≥ 1: suppose c·P^m + Σ_s c_s (t^s)^m = 0. The coefficient of t^a in P^m equals the coefficient of y in R^m, which is m·R(0)^{m−1}·[y]R = m ≠ 0. The term t^{sm} equals t^a only if sm = a. That is impossible for s ∈ S_a: s = 0 gives 0 ≠ a, s = 1 gives m ≠ a, and s ≥ a+1 gives sm > a. So c = 0. The remaining powers t^{sm} are distinct monomials, so all c_s = 0, and m ∉ T(Q_a).

The members of Q_a are pairwise non-proportional: the monomials are distinct, and P has nonzero coefficients at both t^0 and t^a (a ≥ 1).

**Step 4: assembly.** Let A = {a_1, ..., a_k} and δ = 1 + Σ a_i². Put each Q_{a_i} in its own pair of variables (x_i, y_i), add {x_0^δ, y_0^δ}, and homogenize at degree δ. By Step 1 the ticket is {a_1} ∪ ... ∪ {a_k} ∪ ∅ = A. This gives r = 2 + Σ_i (|S_{a_i}| + 1) forms in n = 2(k+1) variables. For two variables, use Step 1′ instead: the extra block {1, t^δ} gets shift 0, block Q_{a_i} gets shift t^{(δ+1)i}, and everything is homogenized at degree D = (δ+1)k + δ. ∎

**Remark (by hand, not in Lean): other fields.** The coefficients of R are rational, so all these families have rational coefficients. For polynomials with rational coefficients, linear dependence over ℂ is the same as linear dependence over ℚ (it is a rank condition on a rational matrix). So the same families show that every finite set of positive integers is a ticket over ℚ and over ℝ, and indeed over any field of characteristic 0.

A direct exact check (rational arithmetic, rank of the m-th powers) confirms that the one-variable family has ticket exactly {a} for a = 1, ..., 8 and all m ≤ 2a + 2. The family sizes are r = 3, 5, 9, 15, 23, 33, 45, 59.

The script [check.py](check.py) computes the tickets of the two-variable families for ten sets A, for m up to 15. All agree with A.

**Examples.** For a = 1 the family is {1 + t, 1, t}, which is Reznick's (1.2)(ii) {x + y, y, x}. For a = 2: R = 1 + y − y²/2, P = 1 + t² − t⁴/2, S_2 = {0, 1, 3, 4}, and P² = 1 + 2t² − t⁶ + t⁸/4.

## Lean

The `lean/` folder holds a Lake package (Mathlib v4.36.0, 876 lines in six files):

* `Reznick/Poly.lean`: R as a truncation of Mathlib's `PowerSeries.binomialSeries`, and the coefficient facts above.
* `Reznick/Block.lean`: the block Q_a (dependent at m = a, independent for m ≠ a, pairwise non-proportional).
* `Reznick/Join.lean`: homogenized blocks in disjoint pairs of variables, the relation-splitting lemma (`relation_iff`) and pairwise independence.
* `Reznick/Shift.lean`: shifted blocks in one variable t, homogenized to binary forms (Step 1′).
* `Reznick/Main.lean`: definitions `IsFamily` (membership in F(r, n, d): r ≥ 2, n ≥ 2, d ≥ 1, homogeneous of degree d, nonzero, pairwise linearly independent) and `ticket`, and the final theorem:

```lean
theorem reznick_conjecture_1 (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) :
    ∃ (r n d : ℕ) (f : Fin r → MvPolynomial (Fin n) ℂ), IsFamily f d ∧ ticket f = ↑A
```

* `Reznick/Binary.lean`: the two-variable form:

```lean
theorem reznick_conjecture_1_binary (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) :
    ∃ (r d : ℕ) (f : Fin r → MvPolynomial (Fin 2) ℂ), IsFamily f d ∧ ticket f = ↑A
```

Both theorems use only the standard axioms. Build: `lake build` in `lean/`. No `sorry`, no `native_decide`.

## Earlier work and searches

Reznick's paper determines T(r, n, d) for r ≤ 3, for (n, d) = (2, 1) and for (r, n, d) = (4, 2, 2). We found no paper or online claim settling Conjecture 1. The search, on 28 December 2026, covered GitHub issues, READMEs and code, DataCite and Zenodo records, the web, and the 13 works that OpenAlex lists as citing the paper.

* Reznick's *Linearly dependent powers of binary quadratic forms* (2019, arXiv 1903.11569) cites the paper but does not take up the conjecture.
* M. DeLand's thesis *Geometry of Rational Curves on Algebraic Varieties* (Columbia, 2009) quotes Reznick's examples and does not treat the conjecture.
* Not read: G. G. Gundersen and W. K. Hayman, *The strength of Cartan's version of Nevanlinna theory* (2004); A. Sładek, *Linear dependence of powers of linear forms* (2015); L. Gao, X. Jiang, K. Liu and C. Song, *Entire solutions of certain type binomial differential equations with two exponential terms* (2025); and the journal version of Reznick's paper (we used the arXiv version).
* Two citing works were judged by title: A. Taveira Blomenhofer, *On uniqueness of power sum decomposition* (2025), and A. Ferudun, *Low-degree curves and smooth Hilbert loci on the Fermat fourfold* (2026). The other citing works were searched by text.
