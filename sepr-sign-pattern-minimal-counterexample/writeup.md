# A 5×5 counterexample to the sepr-sequence conjecture for sign patterns (smallest possible order)

**AI-assisted proof (Claude)**

**Source.** L. Hogben, J. C.-H. Lin, D. D. Olesky, P. van den Driessche, "The sepr-sets of sign patterns", arXiv:1807.04874 (Conjecture 3.8); Linear Multilinear Algebra (2019), doi 10.1080/03081087.2019.1570067 (there numbered Conjecture 3.1, per Shitov; journal text unread).

**Conjecture.** For an n×n sign pattern P the following are equivalent: (1) P has a unique sepr-sequence; (2) for each k, either every k×k principal subpattern has a signed determinant, or t\_k(P) = S\* and there are three k×k principal subpatterns with signed determinants +, −, 0. The authors prove (2) ⇒ (1) (their Cor. 3.5) and (1) ⇒ (2) for n ≤ 4 (their Prop. 3.13).

**Already disproved; what is new.** The conjecture was already disproved by Y. Shitov, "One more counterexample on sign patterns", arXiv:1902.00897 (2019), with a 12×12 pattern (condition (2) fails at order k = 9). Shitov's note is one page: it gives the 12×12 example and a Mathematica worksheet, and says nothing about smaller orders. What is new here is a counterexample of order 5. By Prop. 3.13 of the source no counterexample of order ≤ 4 exists, so 5 is the smallest possible order.

**The pattern.**

    Q = [ − + + 0 − ]
        [ + − 0 0 0 ]
        [ − 0 + 0 0 ]
        [ 0 0 0 − 0 ]
        [ 0 − 0 − 0 ]

Write a matrix in Q(Q) with entries ±x\_ij, where every x\_ij > 0. Its principal minors are as follows. "amb" means ambiguous, i.e. the standard expression has terms of both signs.

- k = 1: −x11, −x22, x33, −x44, 0. All are signed.
- k = 2: [12] = x11x22 − x12x21 (amb), [13] = x13x31 − x11x33 (amb), [14] = x11x44 > 0, [23] = −x22x33 < 0, [24] > 0, [34] < 0, and the rest are 0.
- k = 3: [123] = x33(x11x22 − x12x21) − x13x22x31 (amb); [124] = −x44(x11x22 − x12x21) (amb); [134] = x44(x11x33 − x13x31) (amb); [125] = x15x21x52 > 0; [234] = x22x33x44 > 0; [135] = [145] = [235] = [245] = [345] = 0.
- k = 4: [1234] = −x44·[123] (amb), [1235] = x15x21x33x52 > 0, [1245] = −x15x21x44x52 < 0, [1345] = [2345] = 0.
- k = 5: det = −x15x21x33x44x52 < 0.

**Claim.** SEPR(Q) = {S\* S\* S\* S\* A−}. So Q has a unique sepr-sequence, but it fails (2) at k = 3.

**Proof.**
- For k = 1, 2 and 4 there are principal subpatterns with signed determinants +, − and 0, so t\_k = S\* for every matrix in Q(Q).
- For k = 5 the determinant is signed negative, so t\_5 = A−.
- For k = 3, every matrix has a positive minor ([234]) and a zero minor ([135]). It also always has a negative minor, by the identity x44·[123] + x33·[124] = −x13 x22 x31 x44 < 0. A positive combination of the two minors is negative, so at least one of them is negative. Hence t\_3 = S\* always.
- Condition (2) fails at k = 3. The subpatterns {1,2,3}, {1,2,4} and {1,3,4} are ambiguous, and no 3×3 principal subpattern has signed determinant −. ∎

**Remark.** The mechanism is a sign that is forced only by a positive combination of ambiguous minors of the same order. Condition (2) cannot see this, because it looks at each subpattern separately. Shitov's 12×12 example also fails (2) at a single level.

**Definitions used (quoted from the source, arXiv v1).**
- Def. 1.1: "tk = A\* if B has both a positive and a negative order-k principal minor, and each order-k principal minor is nonzero; tk = A+ (respectively, tk = A−) if each order-k principal minor is positive (respectively, negative); tk = N if each order-k principal minor is zero; tk = S\* if B has each a positive, a negative, and a zero order-k principal minor; tk = S+ (respectively, tk = S−) if B has both a zero and a nonzero order-k principal minor, and each nonzero order-k principal minor is positive (respectively, negative)."
- Def. 1.2: "The sepr-set of P, denoted by SEPR(P), is the set of sepr-sequences of matrices in Q(P). A sign pattern P has a unique sepr-sequence if SEPR(P) has exactly one element."
- "An n × n sign pattern P has a signed determinant if the determinants of all matrices in Q(P) have the same sign."

**Lean.** The single file [lean/SeprCounterexample.lean](lean/SeprCounterexample.lean) (Lean 4.36.0 with Mathlib v4.36.0) checks the whole claim: about 350 lines, standard axioms only, no `sorry`, no `native_decide`.
- Definitions follow the paper:
  - `InClass P B` is B ∈ Q(P), for every real matrix B.
  - `pminor B S` is the principal minor B[α].
  - `psub P S` is the principal subpattern P[α].
  - `tk B k` is the letter of Def. 1.1, computed from which signs occur among the order-k principal minors.
  - `sepr`, `SEPR` and `SignedDet` follow Def. 1.2 and the signed-determinant definition. A signed determinant is quantified over all real matrices in Q(P[α]).
  - `Cond2At P k` is condition (2) at order k.
- `Q_unique_sepr : SEPR Q = {S* S* S* S* A−}`.
- `Q_not_cond2 : ¬ Cond2At Q 3`.
- `conjecture_3_8_fails`: (∃ s, SEPR Q = {s}) ∧ ¬ (∀ k ∈ [1,5], Cond2At Q k).
- Ambiguity of Q[{1,2,3}] uses two explicit matrices in Q(Q). In the second, entries (1,2), (2,1), (1,3) and (3,1) have modulus 1/2, so the minor is 1/2 there, against −1 when all moduli are 1.

**Check.** [scripts/check.py](scripts/check.py) (sympy, exact) recomputes every principal minor, classifies each as signed or ambiguous from the signs of its terms, and verifies the identity.

**Claims check (31 Dec 2026).**
- Searched and found no claim of a smaller counterexample: GitHub issue, code and README searches ("sepr", authors, arXiv ids); indexes of AI-written preprints and results; OpenAlex. The source has 3 citers: Shitov 2019, and two 2021 Mathematical Notes papers on spectra of sign patterns (unread, about a different problem by title).
- Unread: the journal version of the source (Linear Multilinear Algebra 2019), where the conjecture is numbered 3.1 according to Shitov.
