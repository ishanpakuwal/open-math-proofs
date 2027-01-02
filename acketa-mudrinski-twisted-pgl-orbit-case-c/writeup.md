# Case (c) of Acketa–Mudrinski occurs: a PGL(2, q²)-orbit made of two TW(2, q²)-orbits

**AI-assisted proof (Claude)**

**Source.** D. M. Acketa, V. Mudrinski, "A family of 4-designs on 26 points", Comment. Math. Univ. Carolinae 37 (1996), no. 4, 843–860 ([dml.cz](https://dml.cz/handle/10338.dmlcz/118892); OpenAlex lists 2 citing works).

**Setting (the paper's definitions, §1.2).** For an odd prime power q, the groups PSL(2, q²) ⊂ PGL(2, q²) act on the projective line over GF(q²). The twisted group TW(2, q²) consists of the maps x ↦ (ax + b)/(cx + d) with ad − bc a non-zero square and x ↦ (ax^q + b)/(cx^q + d) with ad − bc a non-square. PSL has index 2 in both PGL and TW. For a k-subset X of the line, PSL(X), PGL(X) and TW(X) denote its orbits.

**Lemma 4 and the question.** The paper's Lemma 4 lists five possible relations. Case (c) is PSL(X) = TW(X) ≠ PGL(X). The paper remarks that this case does not occur for q² = 25, k = 6. **Open problem 1** (verbatim): "Does there exist a k-PGL(2, q²)-orbit for some odd prime power q and some natural number k, that includes two k-TW(2, q²)-orbits? It would correspond to Case (c) of Lemma 4, the only one of the five cases that does not exist with q = 5 and k = 6."

## Answer: yes

**q = 3, k = 5.** Let GF(9) = GF(3)(i) with i² = −1, and put X = {2, i, 2 + i, 1 + 2i, 2 + 2i}. Then

- |PSL(X)| = |TW(X)| = 36, so PSL(X) = TW(X);
- |PGL(X)| = 72, and PGL(X) = TW(X) ⊔ TW(Y) for any Y ∈ PGL(X) \ PSL(X).

So the 5-PGL(2, 9)-orbit of X contains exactly two 5-TW(2, 9)-orbits. This is Case (c).

**q = 5, k = 9.** Let GF(25) = GF(5)(t) with t² = 2. The 9-set X = {0, 2, 3, 4, 2+t, 3+t, 1+2t, 4+2t, ∞} gives |PSL(X)| = |TW(X)| = 1950 and |PGL(X)| = 3900, again Case (c). So the case occurs for q = 5 too, just not with k = 6.

**Why this is Case (c).** Let H = PSL·⟨δ, φ⟩, where δ is a non-square diagonal map and φ : x ↦ x^q, so H/PSL ≅ Z₂ × Z₂ with cosets PSL, δPSL (the rest of PGL), φPSL and δφPSL (the rest of TW). PSL(X) is invariant under a coset exactly when that coset meets the set stabiliser of X. So Case (c) holds exactly when the stabiliser of X in H meets δφPSL but not δPSL. For the sets above, the stabiliser meets PSL and δφPSL only. We found them as unions of cycles of one twisted map.

## Checks

- `verify.py` is a self-contained check. It builds GF(q²), all of PGL(2, q²) and the maps x ↦ (ax^q + b)/(cx^q + d), forms the three groups by the paper's definitions, and prints the orbit sizes and the Case (c) test for both examples. It runs in about 1 second.
- `search.py` is the random search that found the sets: unions of cycles of a random twisted element, tested by the coset image of the set stabiliser. Its "none found" lines for other k are not proofs that no example exists.

## Lean

`lean/AM/Main.lean` (Lean 4.36.0 + Mathlib, no `native_decide`, no `sorry`; `#print axioms` gives propext, Classical.choice and Quot.sound for every theorem) checks the q = 3 example with the paper's definitions. GF(9) is GF(3)(i) with i² = −1 (`field_facts` checks commutativity, associativity, distributivity, inverses and that x ↦ x³ is a + bi ↦ a − bi). The projective line is `Option F`, with `none` standing for ∞. One matrix with first non-zero entry 1 stands for each element of PGL(2,9): `card_PGLmats` says there are 720. PSL keeps the square-determinant maps, and TW adds the maps x ↦ (a x³ + b)/(c x³ + d) with non-square determinant.

- `AM.case_c_sizes`: |PSL(X)| = 36, |TW(X)| = 36, |PGL(X)| = 72.
- `AM.case_c`: PSL(X) = TW(X) and TW(X) ≠ PGL(X), which is Case (c) of Lemma 4.
- `AM.open_problem_1`: for Y = δ(X), with δ : x ↦ x/(1 + i) (a non-square determinant), Y lies in PGL(X), TW(Y) ≠ TW(X), the two are disjoint, and PGL(X) = TW(X) ∪ TW(Y).

The kernel check (`decide +kernel`) codes each 5-set by a 10-bit number. `code_inj` proves the code injective, so the orbit statements follow from the coded ones. The whole file checks in about 4 minutes.

## Earlier claims

None found: our own results; the READMEs of MathNotSlop, 12fn, Toolblox, kolinhuang, wray-lee and hundred-papers, and He's index (Acketa, Mudrinski, twisted PGL, 4-designs on 26 points); isitsolved/journal code search; OpenAlex title search; GitHub README, issue and code searches (Acketa; "twisted" "PGL(2" design). OpenAlex lists two citing works. The 2009 paper "Some new 2-designs from a wreath product on 18 points" (Mat. Moravica, 2009) was read: it cites other Acketa–Mudrinski papers but does not mention TW(2, q²), Open problem 1 or Case (c). The 2003 survey of Acketa's results (Novi Sad J. Math. 33 (2003)) is unread; we could not access it.
