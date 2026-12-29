# Equational laws are not stable in general

**AI-assisted proof (Claude)**

**Lean status:** Complete for Theorems 1, 2 and 3, standard axioms only.

## The question

The Equational Theories Project paper (Bolan et al., arXiv 2512.07087, open questions in the conclusions) asks how stable a law E is: "if a finite magma satisfies a law E some proportion 1 − ε of the time, with ε small, can the magma be perturbed into one that satisfies E exactly?"

For some laws the answer is yes, for example x◇y = y◇x (change one of each pair of disagreeing entries). In general it is no, already for laws with two or three operations. It stays no for a law whose near models satisfy *every algebraic consequence* of the law almost everywhere.

**How distance is measured.** A partial map from M to N, defined on A ⊂ M and injective there, *respects* a pair (x,y) of M × M if x, y, x◇y ∈ A and φ(x◇y) = φ(x)◇φ(y). Counting the pairs that are not respected allows elements to be added or removed as well as table entries to be changed. With A = M = N and φ the identity it is the number of table entries that differ.

- **Theorem 1.** Equation 12 of the project's list, x = x◇(y◇z), and Equation 387, x◇y = (y◇y)◇x, are not stable. For every ε > 0 there are arbitrarily large finite magmas that violate the law on at most a fraction ε of the assignments, such that every injective partial map into every exact model, finite or infinite, fails on at least a fraction 1 − ε of the pairs (Equation 12), or 1/2 − ε (Equation 387).
- **Theorem 2.** There is an explicit single law E, with 4 variables and 42 operations, and finite magmas M₁, M₂, … of growing size, such that every equation that follows from E fails in Mₖ on a fraction of the assignments tending to 0, while every injective partial map from Mₖ into every finite model of E fails on at least a fraction 1/2106 of the pairs.
- **Theorem 3.** Equation 2076, x = ((x◇y)◇z)◇(y◇z), is not stable on a fixed set: for every ε > 0 there are arbitrarily large finite magmas violating it on at most a fraction ε of the assignments, from which every exact operation on the same set differs in at least a fraction 1 − ε of the table.

In all three cases exact models exist on every set: x◇y = x for Equation 12, for E and for Equation 2076, and a constant operation for Equation 387.

## What was known

Zoltan Kocsis gave an example on the project's Zulip channel, in the topics "854" (24 October 2024) and "FINITE: 677 -> 255" (17 December 2024), showing that a *system* of laws can be unstable. On {0,…,n} let 0 be an identity, x◇x = 0, and x◇y = min(x,y) otherwise. For large n the three axioms "0 is an identity", x◇x = 0 and associativity hold for almost all inputs, but the table is a constant fraction away from every group. In the December topic Terence Tao compares the question with linearity testing (Blum, Luby and Rubinfeld) and doubts that Equation 677 is stable, and Kocsis asks whether a table on which all algebraic consequences of 677 hold with high probability must be close to an exact model.

Theorem 1 uses the same mechanism as that example: a law may hold at almost all inputs while the few inputs where it fails (such as x = y) are the ones that carry its consequences. Kocsis's example does not itself settle the usual single laws for the same groups. The six laws in the project's list that define groups of exponent 2, such as x = (y◇z)◇(y◇(x◇z)), fail in it on a large fraction of inputs, because min loses information. We have not excluded that a longer single law works with it, but Theorem 1 makes this unnecessary.

Theorem 2 answers the analogue of Kocsis's last question for laws in general: no. It says nothing about 677 itself.

## Proof of Theorem 1

**Equation 12.** *Exact models.* Every element is a product, since y = y◇(y◇y). So x◇y = x◇(y◇(y◇y)) = x: the only models are the left projections.

*Near models.* On {0,…,n} let x◇0 = x and x◇y = 0 for y ≠ 0. If z ≠ 0 then y◇z = 0, so x◇(y◇z) = x. The law can fail only for z = 0, a fraction 1/(n+1) of the assignments.

*Distance.* For x, y ≠ 0 we have x◇y = 0. If φ respected (x,y), then φ(0) = φ(x)◇φ(y) = φ(x), against injectivity. So all n² such pairs fail. ∎

**Equation 387.** *Exact models are commutative.* Write s(y) = y◇y. The law for x = s(y) and for x = y gives s(y)◇y = s(y)◇s(y) and s(y) = s(y)◇y, so s(y)◇s(y) = s(y). Then x◇s(y) = s(s(y))◇x = s(y)◇x = x◇y. So x◇y = s(y)◇x = s(y)◇s(x) = s(s(x))◇s(y) = s(x)◇s(y) = s(x)◇y = y◇x. (The project already has this implication.)

*Near models.* On {0,…,n} let 0◇y = y, x◇x = 0, and x◇y = x otherwise. Then y◇y = 0, so (y◇y)◇x = x, which equals x◇y unless x = 0 or x = y. At most 2(n+1) of the (n+1)² assignments fail.

*Distance.* For distinct nonzero x, y we have x◇y = x and y◇x = y. If φ respected both pairs, commutativity would give φ(x) = φ(y). So at least half of these pairs fail. ∎

**Other short laws.** The same test, run over all 4694 laws of the project with the project's implication table (scripts/scan\_short\_laws.py), finds 346 laws that are unstable for this reason. Of these, 92 have no finite model beyond the one-element one and 254 do. This count is a computation, not part of the Lean proof, and it is a lower bound: other near models may show more laws to be unstable.

## Proof of Theorem 2

**The law.** Put a = y, b = y◇z, c = (y◇z)◇z, d = ((y◇z)◇z)◇z. The law E is

x = x◇w◇w ◇b◇c ◇a◇d◇a◇d ◇c◇b ◇d◇a◇d◇a◇d◇a◇d◇a,

bracketed to the left. It has 42 operations.

**Models of the shape L × Z/9.** Let g₀,…,g₃ be involutions of a set L and g₄ = … = g₈ = 1. Define (u,i)◇(v,j) = (g\_j(u), i+1). If y has type j, then a, b, c, d have types j, j+1, j+2, j+3. After 18 multiplications the type of x returns to itself. The two factors w cancel on L. So E says that for each j a word in g\_j,…,g\_{j+3} is trivial. For j = 0 this word is, up to the use of g\_k² = 1, the relation A⁻¹B²A = B⁴ with B = g₃g₀ and A = g₂g₁, a relation of Baumslag–Solitar type BS(2,4). For the other j it is trivial because of the letters equal to 1.

**Near models.** Let L = Z/(H+1) × P × {+,−}. The letters g₁, g₂, g₃ send (h,p,s) to (1−h,p,−s), (−h,p,−s), (h,p,−s), and g₀ exchanges (h,p,+) and (h,β\_h p,−). Then A lowers the level h by one, and B acts on level h by β\_h, or by its inverse on the − sheet. The relation holds at every point of level h ≠ 0 if β\_h⁴ = β\_{h−1}². We also want β\_{h−1} and β\_h² to commute at no point.

Such permutations exist. Start with Z/4 and β₀ = +1. Given β on P with a 2-colouring that β flips and with β² without fixed points, replace P by P × {0,1}. For p of the first colour set β′(p,0) = (βp,0), β′(p,1) = (β³p,1). For p of the second colour set β′(p,0) = (β⁻¹p,1), β′(p,1) = (β⁻¹p,0). Then β′⁴ = β² on both copies, β′ flips the colouring, β′² moves every point, and β, β′² commute nowhere.

**Consequences hold almost everywhere.** E holds in the near model whenever x has level ≠ 0. For any term t, the location of t is the location of its leftmost variable moved by a permutation that depends only on the types of the variables. So for random inputs the level of t is uniform, and is 0 with probability 1/(H+1). An equation that follows from E has a derivation using finitely many instances of E, by completeness of equational logic. Each instance fails only if the term put in for x has level 0. So the equation fails on a fraction at most C/(H+1), with C depending only on the derivation.

**Exact finite models.** Let N be a finite model, fix a, b, c, d for some y, z, and let Q₀,…,Q₃ be the right multiplications by a, b, c, d. The law makes every right multiplication injective, so these are permutations. The law for each w says that R\_w² is the same permutation ζ for all w, namely the inverse of the rest of the word. So ζ commutes with every Q\_k. Modulo ⟨ζ⟩ the Q\_k are involutions satisfying the relation above: B² is conjugate to B⁴ by A. In a finite group B² and B⁴ then have the same order, so B² is a power of B⁴ = A⁻¹B²A, and hence commutes with A⁻¹BA. So the commutator K of A⁻¹BA and B², a word of 20 letters, is a power of ζ in N.

In the near model, K moves the location of every point of level ≠ 0, while ζ only shifts types by 2.

**Distance.** Let |L| = n, |M| = 9n, let φ be injective on A, and let D be the set of pairs that are not respected. Suppose |D| < |M|²/2106 = n²/26. For a location u, let c(u) be the number of pairs (x,(u,k)) ∈ D with k ≤ 3, and e(u) the number of pairs ((u,k),(v,4)) ∈ D with k ≤ 2. Summed over u each is at most |D|, so some u has e(u) + 25c(u) < n. As e(u) < n, there is a v for which none of the three pairs ((u,k),(v,4)) lies in D. Take y = (u,0) and z = (v,4). Then a, b, c, d are (u,0),…,(u,3), and φ carries them to the corresponding elements of N formed from φ(y), φ(z).

Now Q\_k agrees through φ with right multiplication by (u,k) at all but c(u) points of M. So the word K agrees at all but 20c(u) points, and ζ, ζ², …, ζ⁹ all agree at all but 90c(u) points. The complement of A has at most |D|/(9n) ≤ n/234 elements. Outside these exceptions, ζ⁹ fixes φ(x), because ζ⁹ = 1 in M. So Kφ(x) = ζᵏφ(x) with k < 9, that is, φ(Kx) = φ(ζᵏx), and Kx = ζᵏx by injectivity. This is impossible at levels ≠ 0, which are at least half of M. But the exceptions number at most 110n/25 + 10n/234 < 9n/2. Contradiction. ∎

## Proof of Theorem 3

**The magmas.** Take F₂ᵏ with x◇y = x + y, and add one element ∞ with x◇∞ = x and ∞◇y = ∞. The size is n = 2ᵏ + 1. The law can fail only when y = ∞, so at most n² of the n³ assignments violate it.

**Finite models of odd size ignore the second argument.** Let M be a finite model and R\_y(x) = x◇y. The law gives R\_{y◇z} R\_z R\_y = 1, so every R\_y is a permutation and R\_{y◇z} = (R\_z R\_y)⁻¹. Applying this to x = ((x◇z)◇z)◇(z◇z) gives R\_x = R\_z R\_x⁻¹ R\_z. Hence all R\_z R\_x⁻¹ and all R\_x⁻¹R\_z are involutions (or 1).

Fix e. The elements s\_a = R\_a R\_e⁻¹ are involutions, and s\_a s\_b = s\_a⁻¹ s\_b = R\_e (R\_a⁻¹R\_b) R\_e⁻¹ is one too, so they commute and generate a 2-group. If |M| is odd this 2-group fixes a point p. With w = R\_e⁻¹(p) this says w◇a = p for all a. Then R\_p = R\_{w◇a} = (R\_a R\_w)⁻¹ for all a, so R\_a does not depend on a.

**Distance.** An exact model on the same n points therefore has constant rows. In the row of x ∈ F₂ᵏ, y ↦ x + y is injective, so at most two entries agree. In total at most 3n entries agree. ∎

This obstruction is one of size only: removing ∞ repairs the example.

## What is checked

- **Lean** (Lean 4.36.0, Mathlib v4.36.0, no `sorry`, standard axioms only, nothing assumed).
  - Theorem 1: `Eq12.equation12_not_flexibly_stable` and `Eq387.equation387_not_flexibly_stable`, with same-set versions `equation12_not_stable` and `equation387_not_stable`, in lean/ShortLawsNotStable.lean.
  - Theorem 2: `ShortLaw.law_not_flexibly_stable`, with the same-set version `ShortLaw.law_not_stable`, in lean/LawUnstableWithConsequences.lean. "Follows from E" is defined there as "holds in every model of E", and completeness of equational logic is proved in the file.
  - Theorem 3: `LawStability.equation2076_not_stable` in lean/Equation2076NotStable.lean.
- **Computer checks.** scripts/check\_short\_laws.py checks the examples of Theorem 1 by brute force and lists all exact models with at most 3 elements. scripts/check\_long\_law.py rebuilds the near models of Theorem 2 for H = 1, 2, 4, 7: all sampled violations have level 0, their rate falls like 1/H, and the commutator fixes points of level 0 only. scripts/scan\_short\_laws.py makes the count of 346 laws.

## Related work and what stays open

That Baumslag–Solitar relations are unstable for permutations is known in group theory (Arzhantseva and Păunescu; Glebsky and Rivera; and work on flexible stability by Becker and Lubotzky). What Theorem 2 adds is the passage to a single law for one binary operation, with the distance measured on the operation table. In property testing, F. Ergün, S. Kannan, S. R. Kumar, R. Rubinfeld and M. Viswanathan (*Spot-checkers*, STOC 1998) show that a cancellative operation that is associative on most triples is close to an associative one, and Y. Inui and F. Le Gall (arXiv 1105.1842) measure distances between magmas by Hamming and edit distance.

Apart from Kocsis's example above, we found no earlier answer. Searched: the project's whole public Zulip archive for the channel (352 topics, 13,412 messages, 26 September 2024 to 23 October 2026), the 36 papers on arXiv that cite the project paper, in full text (the others by title), the project's GitHub issues and pull requests, GitHub code, DataCite, and the group-stability literature named above.

Open: which of the 4694 short laws are stable; whether one of them is unstable in the sense of Theorem 2; and what happens if every equation that holds in all *finite* models of the law is required to hold almost everywhere. In Theorem 2 one such equation fails on a large part of the inputs.
