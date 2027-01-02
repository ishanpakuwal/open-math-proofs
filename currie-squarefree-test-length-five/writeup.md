# Square-free images of Thue's ternary words: test length 5 is enough, and optimal

**AI-assisted proof (Claude)**

**Summary.** For Thue's ternary square-free words of the classes {aba, cbc} and {aba, aca}, testing a morphism on factors of length 5 is enough, and 5 is optimal. The paper has 7 (arXiv version) and 8 (journal version). Problem 1 ("is 7 optimal?") appears only in the arXiv version. Full proof in Lean.

## The question

J. D. Currie, *Finite test sets for morphisms which are square-free on some of Thue's square-free ternary words*, [arXiv:1902.05651](https://arxiv.org/abs/1902.05651) (v1, 2019); journal version J. Integer Sequences 22 (2019), Article 19.8.2. Let Σ = {a, b, c} and let w be an infinite square-free word over Σ with no factor in S1 = {aba, cbc} (the class of the word vtm) or in S2 = {aba, aca}. The arXiv version's Theorem 1: for every non-erasing morphism f : Σ* → T*, f(w) is square-free if and only if f is square-free on the factors of w of length at most 7. The journal version states the same theorem with length 8.

(The arXiv abstract and introduction print S1 = {aba, bcb}, but no infinite square-free word avoids aba and bcb (the longest has length 23); the arXiv Lemma 7, the word vtm (which avoids 010 and 212) and the journal version all use {aba, cbc}.)

**Problem 1 (Currie, arXiv version).** Is the constant 7 in Theorem 1 optimal?

(The journal version does not repeat Problem 1; it keeps only the S3 question, which is the arXiv Problem 2.)

## Result

**Theorem.** Let w be as above (either class). A non-erasing morphism f has f(w) square-free if and only if f is square-free on the factors of w of length at most 5. The constant 5 cannot be lowered for any such w: the morphism
f(a) = A, f(b) = B, f(c) = CDJBABCJ
is square-free on every square-free word of length ≤ 4 avoiding S1 (resp. S2), yet f(cbabc) contains a square, and cbabc is a factor of every infinite word of either class.

So the answer to Problem 1 is **no**: 7 is not optimal, and the optimal constant is 5. This also improves the published constant 8 of the journal version to 5, which cannot be improved.

(Here and below letters are named so that S1 = {aba, cbc}, S2 = {aba, aca}; in the scripts a, b, c are 0, 1, 2.)

## Finite facts (checked by exhaustive search, in Lean: `CU/Search.lean`, `CU/Main.lean`)

A word "is unavoidable" in a class if no infinite square-free word of the class avoids it; this is checked by a depth-first search showing that the words avoiding it have bounded length.

- (F1) Every square-free word of length 3 other than aba, cbc is unavoidable in class S1; other than aba, aca, in class S2 (Thue's theorem; longest avoiders have length ≤ 29).
- (F2) In class S2, abca and acba are unavoidable (longest avoiders: length 32).
- (F3) cbabc is unavoidable in both classes (longest avoiders 23 and 21), f(cbabc) has a square, and f is square-free on all square-free length-≤4 words avoiding S1, resp. S2.

Since w is infinite, every unavoidable word is a factor of w. Also every square-free word of length 2 is a factor of w (by (F1)).

## Proof that 5 suffices

We follow the arXiv version of Currie's proof (lemma numbers as there) and point out the one place where his constant 7 is used (his Lemma 5); there we add a case analysis. Assume f is square-free on factors of w of length ≤ 5, and suppose f(w) contains a square xx with |x| minimal. Write A\_ℓ = f(a\_ℓ) and, as in the paper, f(w) = uxxv with u = A\_0…A\_{i−1}A′\_i, ux = A\_0…A\_{j−1}A′\_j, uxx = A\_0…A\_{k−1}A′\_k, where A′\_ℓ is a proper prefix of A\_ℓ and A\_ℓ = A′\_ℓA″\_ℓ (A″\_ℓ ≠ ε). Then

x = A″\_i A\_{i+1}…A\_{j−1} A′\_j = A″\_j A\_{j+1}…A\_{k−1} A′\_k.  (1)

Since f(a\_i…a\_k) contains xx, k − i ≥ 5. Currie's Lemmas 1, 2 and Remark 2 use only factors of length ≤ 3 and k − i ≥ 5, so they hold here: f(χ) ⊑ f(y) for a letter y forces |χ| ≤ 3; f(y) a prefix or suffix of f(y′) forces y = y′; and i < j < k. Put m = j − i − 1 and n = k − j − 1, so m + n = k − i − 2 ≥ 3.

**Lemma 3′ (Currie's Lemmas 3 and 4 with r ≥ 3 inner letters).** Currie's proof of Lemma 3 (u = s f(χxyz) p, u a suffix of f(t), s a suffix of f(α), p a non-empty prefix of f(β)) uses square-freeness of f only on tβ, tzβ, tyzβ, txyzβ and δxyzβ, all of length ≤ 5. So Lemmas 3 and 4 hold under our hypothesis. Moreover, for r ≤ 2 inner letters y\_1…y\_r (u = s f(y\_1…y\_r) p, with δ the letter before y\_1) the same argument proves: t = β, y\_1, …, y\_r ≠ t, δ ≠ t, and f(t y\_l…y\_r t) contains a square for each l (so t y\_l … y\_r t is not a factor of w); the final contradiction is missing only because δy\_1…y\_r is then a square-free word of length ≤ 3 over Σ∖{t}. Hence, writing Σ∖{t} = {p, q}:
- r = 2: δ y\_1 y\_2 = pqp; r = 1: δ y\_1 = pq.
The mirror statements hold for Lemma 4.

**Lemma 5′.** |A″\_j| + |A′\_j| ≤ |x| and |A″\_i| + |A′\_k| ≤ |x|.

*Proof.* Currie's argument shows that if the first inequality fails then Lemma 3 applies on the left with the m letters a\_{i+1}…a\_{j−1} (t = a\_j, α = a\_i, β = a\_j) and Lemma 4 applies on the right with the n letters a\_{j+1}…a\_{k−1}; if the second fails, Lemma 4 applies with the m letters (t = a\_k, α = a\_i, β = a\_j) and Lemma 3 with the n letters (t = a\_i, α = a\_j, β = a\_k). By Lemma 3′ each side with ≥ 3 inner letters (use the last, resp. first, three) gives a contradiction, so m, n ≤ 2, and with m + n ≥ 3, (m, n) ∈ {(1,2), (2,1), (2,2)}.

*Second inequality fails.* The left side (Lemma 4′, t = a\_k, α = a\_i) gives a\_i = a\_k = t, inner letters ≠ t, a\_j ≠ t, and a\_{i+1}…a\_j is a square-free word over Σ∖{t}: a\_i…a\_j = tqpq (m = 2) or tqp (m = 1). The right side (Lemma 3′, t = a\_i, α = a\_j, β = a\_k) gives a\_j…a\_k = p′q′p′t (n = 2) or p′q′t (n = 1) with p′ = a\_j ≠ q′. Joining at a\_j, the three cases give a\_i…a\_k = tqpqpqt, tqpqpt, tqpqpt, all containing the square qpqp. Impossible.

*First inequality fails.* Let a = |A′\_j|, b = |A″\_j|, e = a + b − |x| ≥ 1. By (1), T = A\_j = A′\_jA″\_j is the factor of xx made of the last a letters of the first x and the first b letters of the second, so T has period |x| and |T| = |x| + e; let B be its prefix of length e, which is also its suffix. Reading (1):

T = B · f(a\_{j+1}…a\_{k−1}) A′\_k · A″\_i f(a\_{i+1}…a\_{j−1}) · B.  (2)

(The first b letters of x are A″\_i f(a\_{i+1}…a\_{j−1}) followed by the first e letters of A′\_j, i.e. of T; symmetrically for the last a letters.) By Lemma 3′, t = a\_j ∉ {a\_{i+1},…,a\_{j−1}, a\_i} and likewise on the right, and:
- left: a\_i…a\_j = pqpt (m = 2) or pqt (m = 1);
- right: a\_j…a\_k = tq′p′q′ (n = 2) or tq′p′ (n = 1), {p′, q′} = {p, q}.

*Case a\_{k−1} = a\_i and a\_{i+1} = a\_k.* Then in (2), f(a\_{k−1}) ends with A″\_i =: s (a non-empty suffix of f(a\_i)) and f(a\_{i+1}) begins with A′\_k =: A. So T contains f(a\_{k−1}) A s f(a\_{i+1}) ⊒ s A s A, a non-empty square inside f(t). Impossible. This covers (2,2) with q′ = q, (1,2) with q′ = q, and (2,1) with q′ = p.

*Remaining cases.* (2,2) with q′ = p: w ⊒ pqptpqp. Its next letter would make pqpq or (pqpt)², so it has no right extension; impossible in an infinite word.
(1,2) with q′ = p (w ⊒ pqtpqp) and (2,1) with q′ = q (w ⊒ pqptqp): from (2) and B being a border of T, f(tpt) and f(tqt) contain squares ((QB)² resp. (BQ′)² across the two copies of T, where Q, Q′ are images of single letters), and so does f(tpqt) resp. f(tqpt). So tpt, tqt and tpqt (resp. tqpt) are not factors of w. In class S1, the two non-factors tpt, tqt with different middle letters contradict (F1) (the two forbidden words aba, cbc have the same middle letter). In class S2, (F1) forces t = a, and then tpqt, tqpt ∈ {abca, acba}, which are factors by (F2). Impossible. ∎

With Lemma 5′, Currie's Lemma 6 goes through unchanged (it uses Lemmas 1, 2, 5 and square-freeness of f on the factor a\_q…a\_j; the paper says this factor has length at most 4, but a\_{q+1}…a\_{j−1} can have 3 letters, so a\_q…a\_j can have 5, which our hypothesis still covers. So length 5 is needed in two places: Lemma 3′ with three inner letters, and here), giving j − i = k − j, A″\_i = A″\_j, A′\_j = A′\_k and a\_{i+ℓ} = a\_{j+ℓ}. So w contains αzβzγ with α = a\_i, β = a\_j, γ = a\_k, |z| = m and 2m + 2 = k − i ≥ 5, i.e. |z| ≥ 2, while f(αβγ) contains the square (A″\_iA′\_j)(A″\_jA′\_k); hence αβγ is not a factor, and (F1) gives αβγ ∈ S.
- Class S1: Currie's Lemma 7 excludes azbza and czbzc for every z.
- Class S2: αβγ = aba or aca. For |z| ≥ 3 Currie's Lemma 8 applies. For |z| = 2 and αβγ = aba: z₁ ∉ {a, b} so z₁ = c; z₂ ≠ c and aca is forbidden, so z₂ = b; then zbz = cbbcb contains bb. The case aca is the same with b, c exchanged.

This contradiction shows f(w) is square-free. ∎

## Computations (support, not needed for the proof)

scripts/uf.c enumerates, for image lengths ≤ ML, every placement of a square inside f(x) for a factor x of length L (starting in the first image, ending in the last), forces its letter equalities by union-find, labels every class freshly (merging letters only adds squares), and tests square-freeness on all factors of length < L. On vtm: 96 morphisms fail first at L = 5 with ML = 8; none fail first at L = 6 or 7 with ML = 20. On a 3,000-letter word of class S2 (scripts/gen2.py): fail-first at L = 5 found, none at L = 6, 7 with ML = 14. These agree with the theorem.

## Earlier claims

Problem 2 of the same paper (class S3 = {aba, bab}) was treated in the MathNotSlop collection (30 Dec 2026: a seven-letter test for S3), which states it makes no claim on Problem 1. No earlier treatment of Problem 1 was found: GitHub issue, code and README searches (arXiv id, author and topic words), the OpenAlex title search, the paper's only OpenAlex citer (Avoiding square-free words on free groups, TCS 2022, unrelated), and the claim collections we track (12fn/open-math-progress, MathNotSlop, kolinhuang0427/open-math-results, KAVentures/conjectures, Z. He's index, isitsolved/journal), and a README search for the surname Currie.

## Lean

`lean/` is a Lake project (Lean 4.36.0, Mathlib v4.36.0; 12 files in `CU/`, about 1,450 lines; clean build about 70 s; `lake env lean Check.lean` prints the axioms: only propext, Classical.choice, Quot.sound; no sorry, no native\_decide).

- `CU.currie_test_length_five`: for `S : Bool` (true: class {aba, cbc}; false: class {aba, aca}, letters a, b, c = 0, 1, 2), any `w : ℕ → Fin 3` that is square-free and has no forbidden factor, and any non-erasing `f : Fin 3 → List β` (any type β): the image of every finite factor of `w` is square-free iff the image of every factor of length ≤ 5 is.
- `CU.currie_sharp`: for every such `w`, the morphism a ↦ A, b ↦ B, c ↦ CDJBABCJ is square-free on all factors of length ≤ 4, yet some factor's image is not square-free.
- The finite facts (F1)–(F3) are proved inside Lean by an exhaustive search over square-free class words of length 33, checked by the kernel (`decide +kernel`, CU/Search.lean, CU/Main.lean). Nothing is cited: Currie's lemmas are reproved in a positional form (CU/SqCtx, Lem5a, Lem5b, Lem6, Final).

## Status

Proved by hand, and completely in Lean (both the theorem and the sharpness, for both classes).
