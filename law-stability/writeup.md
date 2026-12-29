# Equational laws are not stable in general

**AI-assisted proof (Claude)**

**Lean status:** Complete for Theorems 1, 2 and 3, standard axioms only.

## The question

The Equational Theories Project paper (Bolan et al., arXiv 2512.07087, open questions in the conclusions) asks how stable a law E is: "if a finite magma satisfies a law E some proportion 1 − ε of the time, with ε small, can the magma be perturbed into one that satisfies E exactly?"

For some laws the answer is yes, for example x◇y = y◇x (change one of each pair of disagreeing entries). In general it is no, already for laws with two or three operations. It stays no for the short law (x◇y)◇(z◇w) = (x◇(z◇w))◇y even if the near models satisfy, almost everywhere, *every equation that is true in all finite models of the law*.

**How distance is measured.** A partial map from M to N, defined on A ⊂ M and injective there, *respects* a pair (x,y) of M × M if x, y, x◇y ∈ A and φ(x◇y) = φ(x)◇φ(y). Counting the pairs that are not respected allows elements to be added or removed as well as table entries to be changed. With A = M = N and φ the identity it is the number of table entries that differ.

- **Theorem 1.** Equation 12 of the project's list, x = x◇(y◇z), and Equation 387, x◇y = (y◇y)◇x, are not stable. For every ε > 0 there are arbitrarily large finite magmas that violate the law on at most a fraction ε of the assignments, such that every injective partial map into every exact model, finite or infinite, fails on at least a fraction 1 − ε of the pairs (Equation 12), or 1/2 − ε (Equation 387).
- **Theorem 2.** Let E be the law (x◇y)◇(z◇w) = (x◇(z◇w))◇y. There are finite magmas M₁, M₂, … of growing size such that every equation that holds in all finite models of E (so E itself and all its algebraic consequences) fails in Mₖ on a fraction of the assignments tending to 0, while every injective partial map from Mₖ into every model of E, finite or infinite, fails on at least a fraction 1/200 of the pairs.
- **Theorem 3.** Equation 2076, x = ((x◇y)◇z)◇(y◇z), is not stable on a fixed set: for every ε > 0 there are arbitrarily large finite magmas violating it on at most a fraction ε of the assignments, from which every exact operation on the same set differs in at least a fraction 1 − ε of the table.

In all cases exact models exist on every set: x◇y = x for Equation 12, for E and for Equation 2076, and a constant operation for Equation 387.

## What was known

Zoltan Kocsis gave an example on the project's Zulip channel, in the topics "854" (24 October 2024) and "FINITE: 677 -> 255" (17 December 2024), showing that a *system* of laws can be unstable. On {0,…,n} let 0 be an identity, x◇x = 0, and x◇y = min(x,y) otherwise. For large n the three axioms "0 is an identity", x◇x = 0 and associativity hold for almost all inputs, but the table is a constant fraction away from every group. In the December topic Terence Tao compares the question with linearity testing (Blum, Luby and Rubinfeld) and doubts that Equation 677 is stable, and Kocsis asks whether a table on which all algebraic consequences of 677 hold with high probability must be close to an exact model.

Theorem 1 uses the same mechanism as that example: a law may hold at almost all inputs while the few inputs where it fails (such as x = y) are the ones that carry its consequences. Kocsis's example does not itself settle the usual single laws for the same groups. The six laws in the project's list that define groups of exponent 2, such as x = (y◇z)◇(y◇(x◇z)), fail in it on a large fraction of inputs, because min loses information. We have not excluded that a longer single law works with it, but Theorem 1 makes this unnecessary.

Theorem 2 answers the analogue of Kocsis's last question for laws in general: no, even if one asks for everything that is true in all finite models (see below for an earlier, slightly weaker answer of this kind). It says nothing about 677 itself.

The idea behind Theorem 2 comes from group theory. A. Ioana (*Stability for product groups and property (τ)*, arXiv 1909.00282) showed that products such as F₂ × Z are unstable for permutations, using a permutation that almost commutes with one generator of a cyclic group but not with its powers, and expander graphs to control approximate solutions. In a magma the operation table supplies a whole group of translations at once, so no expanders are needed and the argument becomes elementary.

## Proof of Theorem 1

**Equation 12.** *Exact models.* Every element is a product, since y = y◇(y◇y). So x◇y = x◇(y◇(y◇y)) = x: the only models are the left projections.

*Near models.* On {0,…,n} let x◇0 = x and x◇y = 0 for y ≠ 0. If z ≠ 0 then y◇z = 0, so x◇(y◇z) = x. The law can fail only for z = 0, a fraction 1/(n+1) of the assignments.

*Distance.* For x, y ≠ 0 we have x◇y = 0. If φ respected (x,y), then φ(0) = φ(x)◇φ(y) = φ(x), against injectivity. So all n² such pairs fail. ∎

**Equation 387.** *Exact models are commutative.* Write s(y) = y◇y. The law for x = s(y) and for x = y gives s(y)◇y = s(y)◇s(y) and s(y) = s(y)◇y, so s(y)◇s(y) = s(y). Then x◇s(y) = s(s(y))◇x = s(y)◇x = x◇y. So x◇y = s(y)◇x = s(y)◇s(x) = s(s(x))◇s(y) = s(x)◇s(y) = s(x)◇y = y◇x. (The project already has this implication.)

*Near models.* On {0,…,n} let 0◇y = y, x◇x = 0, and x◇y = x otherwise. Then y◇y = 0, so (y◇y)◇x = x, which equals x◇y unless x = 0 or x = y. At most 2(n+1) of the (n+1)² assignments fail.

*Distance.* For distinct nonzero x, y we have x◇y = x and y◇x = y. If φ respected both pairs, commutativity would give φ(x) = φ(y). So at least half of these pairs fail. ∎

**Other short laws.** The same test, run over all 4694 laws of the project with the project's implication table (scripts/scan\_short\_laws.py), finds 346 laws that are unstable for this reason. Of these, 92 have no finite model beyond the one-element one and 254 do. This count is a computation, not part of the Lean proof, and it is a lower bound: other near models may show more laws to be unstable.

## Proof of Theorem 2

Write R\_y(x) = x◇y. The law E says that R\_u commutes with R\_y whenever u is a product and y is any element.

**Near models.** Let n = 4q and Z = Z/n. Let T(x) = x + 1, and let S be the permutation of Z that swaps the first two quarters: S(x) = x + q for 0 ≤ x < q, S(x) = x − q for q ≤ x < 2q, and S(x) = x otherwise. The magma M has 3n + 1 elements: points p\_x, translations t\_x and swaps s\_x for x ∈ Z, and a sink ∞. Put

- p\_x ◇ p\_y = p\_x ◇ ∞ = p\_{x+1}, p\_x ◇ t\_y = p\_{x+y}, p\_x ◇ s\_y = p\_{S(x)},
- a ◇ b = ∞ if a is not a point.

Every product is a point or ∞, so it acts on points from the right as T. Now T commutes with all translations, and S(x+1) = S(x) + 1 except for x = q−1, 2q−1, 4q−1. So E fails only if x is one of these three points and y is a swap. On the other hand S(x+2q) ≠ S(x) + 2q for *every* x: S almost commutes with T, but not at all with T²ᵠ.

**Everything true in finite models holds almost everywhere.** For a term s, record its leftmost variable, the list of those right factors that are single variables, in order, and the number of right factors that are products. For example ((x◇y)◇(z◇w))◇z gives x, (y,z), 1. We claim that an equation s = t that holds in all finite models of E is trivial or has products on both sides with equal records.

To see this, take K larger than both terms and let N consist of the variables and the pairs (ℓ,k), with ℓ a list of variables of length at most K and 0 ≤ k ≤ K. Read a variable v on the left of a product as ((v),0). Let (ℓ,k)◇v append v to ℓ, and let (ℓ,k)◇(ℓ′,k′) increase k by 1; at the limits nothing changes. This finite magma satisfies E, since the two kinds of step act on different coordinates, and evaluating a product at the variables themselves returns its record.

Now let s and t be products with equal records and evaluate them in M. If the leftmost variable is not a point, both values are ∞. If it is the point p\_x, the values are p\_{V(x)} and p\_{W(x)}, where V and W are words in T and the R\_v that differ only in the positions of the letters T, and that do not depend on x. Moving a T past one letter changes the word at 3 points at most. So V(x) = W(x) for all x outside a set of bounded size, and s = t fails on a fraction O(1/n) of the assignments.

**Distance.** Let N be any model of E, let φ be injective on A ⊂ M, let D be the set of pairs that are not respected, and suppose |D| < n²/19.

*A central letter.* Averaging over x gives a point u = p\_x ◇ p\_y with (p\_x,p\_y) ∉ D such that (p\_z,u) ∈ D for fewer than n/18 of the z. As φ(u) = φ(p\_x)◇φ(p\_y) is a product in N, the map τ(a) = a◇φ(u) satisfies τ(a◇b) = τ(a)◇b for all a, b ∈ N, by E. The same holds for all powers of τ.

*Amplification.* Let Xⱼ be the set of x with τʲ(φ(p\_x)) ≠ φ(p\_{x+j}). We show |Xⱼ| < 2n/5 for all j. Call x good if (p\_x,t\_y) ∈ D for fewer than n/5 of the y. All but at most 5n/19 of the x are good. Suppose that some x ∉ Xⱼ is good and x + j is good too. For all but fewer than 2n/5 of the y, φ respects both (p\_x,t\_y) and (p\_{x+j},t\_y), and then

τʲ(φ(p\_{x+y})) = τʲ(φ(p\_x)◇φ(t\_y)) = τʲ(φ(p\_x))◇φ(t\_y) = φ(p\_{x+j})◇φ(t\_y) = φ(p\_{x+y+j}).

So x + y ∉ Xⱼ for these y, and |Xⱼ| < 2n/5. In words: one good point at which τʲ is right makes it right at most points, so errors do not accumulate as j grows. Now use induction. X₀ is empty. If |Xⱼ| < 2n/5, then x ∉ Xⱼ₊₁ whenever x ∉ Xⱼ and (p\_{x+j},u) ∉ D. As 2/5 + 1/18 + 5/19 + 5/19 < 1, some such x is good with x + j + 1 good, and so |Xⱼ₊₁| < 2n/5.

*Contradiction.* Choose a swap s with (p\_x,s) ∈ D for fewer than n/19 of the x, and put h = 2q. Fewer than n/19 points lie outside A. As 2·(2/5) + 3/19 < 1, there is an x with x, S(x) ∉ X\_h, with (p\_x,s), (p\_{x+h},s) ∉ D and with p\_{S(x)+h} ∈ A. Then

φ(p\_{S(x)+h}) = τʰ(φ(p\_{S(x)})) = τʰ(φ(p\_x)◇φ(s)) = τʰ(φ(p\_x))◇φ(s) = φ(p\_{x+h})◇φ(s) = φ(p\_{S(x+h)}).

By injectivity S(x) + h = S(x+h), which is false for every x.

So |D| ≥ n²/19, and this is at least (3n+1)²/200 for n ≥ 8. ∎

## Proof of Theorem 3

**The magmas.** Take F₂ᵏ with x◇y = x + y, and add one element ∞ with x◇∞ = x and ∞◇y = ∞. The size is n = 2ᵏ + 1. The law can fail only when y = ∞, so at most n² of the n³ assignments violate it.

**Finite models of odd size ignore the second argument.** Let M be a finite model and R\_y(x) = x◇y. The law gives R\_{y◇z} R\_z R\_y = 1, so every R\_y is a permutation and R\_{y◇z} = (R\_z R\_y)⁻¹. Applying this to x = ((x◇z)◇z)◇(z◇z) gives R\_x = R\_z R\_x⁻¹ R\_z. Hence all R\_z R\_x⁻¹ and all R\_x⁻¹R\_z are involutions (or 1).

Fix e. The elements s\_a = R\_a R\_e⁻¹ are involutions, and s\_a s\_b = s\_a⁻¹ s\_b = R\_e (R\_a⁻¹R\_b) R\_e⁻¹ is one too, so they commute and generate a 2-group. If |M| is odd this 2-group fixes a point p. With w = R\_e⁻¹(p) this says w◇a = p for all a. Then R\_p = R\_{w◇a} = (R\_a R\_w)⁻¹ for all a, so R\_a does not depend on a.

**Distance.** An exact model on the same n points therefore has constant rows. In the row of x ∈ F₂ᵏ, y ↦ x + y is injective, so at most two entries agree. In total at most 3n entries agree. ∎

This obstruction is one of size only: removing ∞ repairs the example.

## What is checked

- **Lean** (Lean 4.36.0, Mathlib v4.36.0, no `sorry`, standard axioms only, nothing assumed).
  - Theorem 1: `Eq12.equation12_not_flexibly_stable` and `Eq387.equation387_not_flexibly_stable`, with same-set versions `equation12_not_stable` and `equation387_not_stable`, in lean/ShortLawsNotStable.lean.
  - Theorem 2: `CentralLaw.law_not_flexibly_stable`, with the same-set version `CentralLaw.law_not_stable`, in lean/CentralLawNotStable.lean.
  - Theorem 3: `LawStability.equation2076_not_stable` in lean/Equation2076NotStable.lean.
- **Computer checks.** scripts/check\_short\_laws.py checks the examples of Theorem 1 by brute force and lists all exact models with at most 3 elements. scripts/check\_central\_law.py checks the violations of E in the near models of Theorem 2 over all assignments for q = 1, 2, 3, and the two properties of S for q up to 40. scripts/scan\_short\_laws.py makes the count of 346 laws.

## Related work and what stays open

Stability of group relations in permutations is a well-developed subject (Glebsky and Rivera; Arzhantseva and Păunescu; Becker, Lubotzky and Thom; Becker and Lubotzky, who introduced the flexible version; Ioana). What Theorem 2 adds is a single short law for one binary operation, with the distance measured on the operation table, and an elementary proof. In property testing, F. Ergün, S. Kannan, S. R. Kumar, R. Rubinfeld and M. Viswanathan (*Spot-checkers*, STOC 1998) show that a cancellative operation that is associative on most triples is close to an associative one, and F. Le Gall and Y. Yoshida (*Property testing for cyclic groups and beyond*, arXiv 1105.1842) measure distances between magmas by Hamming and edit distance.

**An earlier answer for a family of laws.** The public GitHub repository [ChenKaichen-SCUT/logics](https://github.com/ChenKaichen-SCUT/logics) (commits of 20 December 2026) already answers the question for every law in which each variable occurs exactly once on each side. Its [work7/paper.tex](https://github.com/ChenKaichen-SCUT/logics/blob/HEAD/work7/paper.tex) states that such a law is stable precisely when its two sides differ by interchanging the two children of the root, and that every other such law is unstable, also when the repair may embed the table injectively into a larger finite model. This covers associativity and the law of Theorem 2, for finite targets. The same file shows that Equation 12 has finite magmas with failure fraction tending to 0 at distance tending to 1 from every exact model, which is the Equation 12 part of Theorem 1, again for finite targets. Its [work9/paper.tex](https://github.com/ChenKaichen-SCUT/logics/blob/HEAD/work9/paper.tex) (Corollary on consequences) adds that for any fixed finite list of universal sentences true in all finite models of such a law, some far table makes each of them fail rarely. A projective Steiner quasigroup example in [work5/paper.tex](https://github.com/ChenKaichen-SCUT/logics/blob/HEAD/work5/paper.tex) shows that associativity is not stable on a fixed set. We read these statements and the construction for the unstable laws, but did not check their proofs in detail. Equations 387 and 2076 are not treated there.

What our results add: in Theorem 2 one sequence of tables satisfies *every* equation true in all finite models of the law almost everywhere, not just a fixed finite list; for all theorems the distance is to every model, finite or infinite, and partial maps (removing elements) are allowed; Equations 387 and 2076 are new; and everything is checked in Lean.

Apart from these two sources (Kocsis's example and the repository above), we found no earlier answer. Searched: the project's whole public Zulip archive for the channel (352 topics, 13,412 messages, 26 September 2024 to 23 October 2026), the 36 papers on arXiv that cite the project paper, in full text (the others by title), the project's GitHub issues and pull requests, GitHub code, DataCite, and the group-stability literature named above.

Open: which of the 4694 short laws are stable, and whether one of them, with at most four operations, is unstable in the sense of Theorem 2.
