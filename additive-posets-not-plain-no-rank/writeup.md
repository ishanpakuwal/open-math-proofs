# Turaev's questions on additive posets: not every finite additive poset is plain or has a rank

**AI-assisted proof (Claude)**

## The questions

V. Turaev, *Additive posets, CW-complexes, and graphs*, arXiv:1605.07798 (v2, 2017), European J. Combin. 2018, doi 10.1016/j.ejc.2017.09.004.

An **additive poset** is an abelian group A with a partial order ≤ such that, for all a, b, c:

- (∗) b ≤ a and c ≤ a imply b + c ≤ a;
- (∗∗) a ≤ b and a ≤ c imply a ≤ a + b + c.

Then A is a vector space over Z/2 (Turaev, Lemma 2.1). The basic example is the **additive powerset** 2^I: subsets of I, ordered by inclusion, with symmetric difference as addition.

Turaev's definitions:

- A is **plain** if it embeds in 2^I for a finite set I (Section 8.1). An embedding is a group monomorphism φ with a ≤ b ⇔ φ(a) ⊆ φ(b).
- Elements a, b are **independent** if a ≤ a + b (Section 4.2).
- A **rank** is a map r : A → {0, 1, 2, …} (Section 13, question 2) such that:
  - r⁻¹(0) = 0;
  - r(a + b) = r(a) + r(b) for independent a, b;
  - for every finite nonempty K ⊂ A, the integer S\_r(K) = Σ\_{∅≠J⊆K} (−1)^{|J|+1} r(Σ\_{a∈J} a) is nonnegative and divisible by 2^{|K|−1}.

Every plain additive poset has a rank: take r(a) = |φ(a)|.

Section 13 ("Open questions") asks:

1. "Are all finite additive posets plain?"
2. "Does every finite additive poset have a rank? Are all finite additive posets having a rank plain? Is every rank of an additive poset induced by an injective morphism into an additive powerset?"

## Results

**Theorem 1.** There is an additive poset P₁ of order 16 (dimension 4) that is **not plain** and has **no rank**. This answers question 1 and the first part of question 2 in the negative.

**Theorem 2.** There is an additive poset P₂ of order 16 that **has a rank** but is **not plain**. This answers the second part of question 2 in the negative.

**Theorem 3** (a further result, by hand, not in Lean). For a finite additive poset, **every rank is induced by an injective morphism into an additive powerset**. This answers the third part of question 2, for finite A, in the positive. More precisely, let O be the set of order-preserving linear functionals A → Z/2. Then:

- the ranks of A are exactly the functions r = Σ\_{f∈O} m\_f·[f = 1] with integers m\_f ≥ 0 whose total is positive at every a ≠ 0;
- A has a rank if and only if the kernels of the functionals in O meet only in 0;
- by Turaev's Theorem 8.1, A is plain if and only if O separates: for every a ≰ b there is f ∈ O with f(a) = 1 and f(b) = 0.

P₂ shows that the two conditions differ.

A computer search ([scripts/s.py](scripts/s.py), SAT) shows that every additive poset of dimension at most 3 is plain. So dimension 4 is the smallest where Theorems 1 and 2 can happen.

## The examples

Write the elements of A = (Z/2)⁴ as 4-bit codes 0, …, 15, with addition being bitwise xor. In both examples, the only strict relations are 0 < x for all x ≠ 0 and the relations listed. Each listed triple is a line {x, y, x+y} of the projective space PG(3,2), with x, y < x+y and nothing else above or below.

**P₁:** 1, 15 < 14; 4, 8 < 12; 5, 6 < 3; 7, 10 < 13; 9, 11 < 2.

These five lines are disjoint and cover all 15 nonzero vectors, so they form a spread of PG(3,2). In each line one point is chosen as the top.

**P₂:** 1, 9 < 8; 4, 6 < 2; 7, 10 < 13. These are three disjoint lines, and the other six points are related only to 0.

Both satisfy (∗) and (∗∗). Each element has at most one element strictly above it other than itself, and the lower set of each top is a subgroup {0, x, y, x+y}.

### Proof of Theorem 1

**Not plain.** If φ : P₁ → 2^I were an embedding, then φ(1) ≠ ∅. For i ∈ φ(1), the map g(a) = [i ∈ φ(a)] is a linear functional with g(1) = 1, and it is order-preserving.

A linear functional g is order-preserving on a line x, y < x+y exactly when its kernel does not meet that line in the top alone. A hyperplane H contains exactly one line of the spread and meets each of the other four in one point. So H must avoid the tops of four of the lines.

Checking the 15 hyperplanes leaves only two order-preserving functionals: codes 6 and 10, i.e. g(a) = a₁ + a₂ and g(a) = a₁ + a₃, where a = a₀ + 2a₁ + 4a₂ + 8a₃. Both vanish at 1, which is a contradiction.

**No rank.** Suppose r is a rank. Additivity on the five independent pairs gives r(14) = r(1) + r(15), r(12) = r(4) + r(8), r(3) = r(5) + r(6), r(13) = r(7) + r(10) and r(2) = r(9) + r(11). Write T(x,y,z) for S\_r({x, y, z}) ≥ 0, which is r(x) + r(y) + r(z) − r(x+y) − r(x+z) − r(y+z) + r(x+y+z). Then:

T(6,8,11) + T(6,9,10) + T(6,12,14) + T(7,8,10) + T(7,8,11) ≥ 0.

Together with the five equalities, this contradicts r(x) ≥ 1 for all x ≠ 0. (This is a Farkas certificate; [scripts/lp.py](scripts/lp.py) finds it, and Lean's `linarith` checks it.) ∎

### Proof of Theorem 2

**Rank.** P₂ has six order-preserving functionals, with codes 6, 8, 10, 11, 14, 15, and their kernels meet only in 0. Let r(a) be the number of these functionals with f(a) = 1. For a single linear functional f and nonempty K, write χ = (−1)^f. Then

2·S\_{[f=1]}(K) = Π\_{a∈K} (1 − χ(a)),

which equals 2^{|K|} if f = 1 on all of K and 0 otherwise. So each S\_{[f=1]}(K) is 0 or 2^{|K|−1}, and S\_r(K) is a sum of such terms. That gives nonnegativity and divisibility. r⁻¹(0) = 0 because the kernels meet only in 0. Additivity on independent pairs is checked directly.

**Not plain.** 1 ≰ 2, but every order-preserving functional with f(1) = 1 also has f(2) = 1 (codes 11 and 15). ∎

### Proof of Theorem 3

Let A be finite of dimension d and let r be a rank.

1. The functions [f = 1], for f a nonzero linear functional, form a basis of the functions A → ℚ that vanish at 0. So r = Σ\_f m\_f [f = 1] for unique rationals m\_f.
2. By the identity above, S\_r(K) = 2^{|K|−1} Σ\_{f = 1 on K} m\_f. Take K = f⁻¹(1), an affine hyperplane that spans A. Only f itself equals 1 on all of K, so S\_r(K) = 2^{|K|−1} m\_f. The rank conditions then give m\_f ∈ {0, 1, 2, …}.
3. Suppose f is not order-preserving. Then there are x ≤ y with f(x) = 1 and f(y) = 0. Now x and x + y are independent, since x ≤ x + (x+y) = y. Using [g(y)=1] = [g(x)=1] + [g(x+y)=1] − 2[g(x) = g(x+y) = 1], additivity r(y) = r(x) + r(x+y) gives Σ\_g m\_g [g(x) = g(x+y) = 1] = 0. Since f(x) = f(x+y) = 1, this forces m\_f = 0.
4. Let I = {(f, j) : f ∈ O, 1 ≤ j ≤ m\_f} and φ(a) = {(f, j) : f(a) = 1}. Then φ is a group homomorphism into 2^I, it preserves order because each f ∈ O does, and |φ(a)| = r(a). Its kernel is r⁻¹(0) = 0, so φ is injective. ∎

Conversely, every injective morphism into a powerset gives a rank (Turaev). This gives the characterisation stated in Theorem 3.

## A remark on topology

Turaev observes (Section 10.1) that the homology poset of a finite CW-complex is always plain. His realisation theorem (Theorem 10.1) is stated for plain additive posets: every plain additive poset is the homology poset of a finite n-dimensional CW-complex, for each n ≥ 2. So P₁ and P₂ are **not** homology posets of any finite CW-complex.

The introduction of the paper says more: "for n ≥ 2, each finite additive poset is realizable as the homology poset of an n-dimensional CW-complex". Theorem 1 shows that this broader sentence fails for finite complexes, and Theorem 10.1 itself is consistent with that. We did not consider infinite complexes.

## What is checked, and how

**Lean 4 + Mathlib** ([lean/AdditivePosets.lean](lean/AdditivePosets.lean), 324 lines, sha256 bd9396d6afb1a017921af9daf53ebc103f091c889a33a8425d605816694e05b2). `#print axioms AddPoset.answer` gives [propext, Classical.choice, Quot.sound]: no sorry, no native\_decide.

- A = `Fin 4 → ZMod 2`. `IsAdditivePoset`, `Plain`, `Indep` and `IsRank` follow Turaev's definitions. `Plain` means a group monomorphism into `Finset (Fin n)`, with symmetric difference as addition and a ≤ b ↔ φ a ⊆ φ b. `IsRank` uses the full alternating-sum condition for every nonempty finite K.
- The headline `AddPoset.answer` says: P₁ is an additive poset, not plain, and has no rank; P₂ is an additive poset with an explicit rank r₂, and is not plain.
- The general lemmas `S_ind`, `prod_val` and `S_sum` show that any sum of indicator functions of linear forms satisfies the alternating-sum conditions for all K.

**Not in Lean:** Theorem 3 (the Fourier inversion step), and the claim that all additive posets of dimension ≤ 3 are plain (SAT search, [scripts/s.py](scripts/s.py) 3).

**Scripts** (run with `python3 -I`):

- [s.py](scripts/s.py) d: SAT search for non-plain additive posets of dimension d.
- [r.py](scripts/r.py) d: SAT search for additive posets that have a rank but are not plain.
- [chk2.py](scripts/chk2.py): independent check of both examples.
- [lp.py](scripts/lp.py): LP and Farkas certificate for "no rank".

## Earlier work and claims search (30 Dec 2026)

- OpenAlex lists no citing works of the journal version (W2398586568). A web search found nothing on these questions.
- No hits in GitHub issue searches (arXiv id, "additive poset", Turaev) or README searches, in indexes of AI-written preprints and results, or in DataCite (Zenodo), including Turaev's later records. One issue in another collection (MathOverflow 310893) uses "additive poset" in an unrelated sense.
- The question section of the journal version (European J. Combin. 2018) was not read; arXiv v2 (2017) still asks the questions.
- Turaev's questions 3 to 5 in the same section (on c(A\_m), c(A ⊕ B) and m-widths) were not studied.
