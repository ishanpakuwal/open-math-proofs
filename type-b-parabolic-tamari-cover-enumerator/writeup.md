# The cover enumerator of the type-B parabolic Tamari lattices TamB(t,1,…,1)

**AI-assisted proof (Claude)**

**Source.** W. Fang, H. Mühle, J.-C. Novelli, *Parabolic Tamari lattices in linear type B*, arXiv:2112.13400, Electron. J. Combin. 31 (2024) P1.65, Conjecture 7.2 (Conjecture 79 in the journal numbering).

**Conjecture 7.2.** Let t > 0 and α = (t,1,…,1), a type-B composition of n. Then

  c_α(x) = Σ_{π ∈ H_α(231)} x^{|Cov(π)|} = Σ_k C(n−t,k) C(n+t,k) x^k,

and consequently |H_α(231)| = C(2n, n−t).

**Status.** Proved below for every t ≥ 1 and n ≥ t, by hand, and in Lean 4 with Mathlib (see "Lean proof" below; standard axioms only, no `native_decide`). The case t = 0 (type-B Narayana numbers, which the paper cites as known) comes out of the same argument and is included in the Lean theorem. Computer checks: the conjectured formula against brute-force enumeration for n ≤ 6 and all t; every lemma of Part A against the same enumeration; the path bijection of Part B for t ≤ 3 and n ≤ 9.

**Companion result.** The paper's other closing prediction, that |H_α(231)| for α = (0,1,…,1,2) is the type-D Catalan number, is proved, with a complete Lean proof, in [type-b-parabolic-tamari-type-d-catalan](../type-b-parabolic-tamari-type-d-catalan) (same definitions; its proof uses the case t = 0 here).

**Earlier claims.** We found no earlier proof (search of 1 Jan 2027). We searched: extended web search for the title and the conjecture; GitHub code, issue and README searches for the arXiv id and the topic words; OpenAlex title search and the 7 citing works of the journal version; Zenodo/DataCite; Z. He's index; isitsolved; the claimant READMEs we track.

---

## 0. Setting and notation

All the facts below come from the paper.

- Elements of H_n are signed permutations π of ±[n], with π(−i) = −π(i). We write them in window notation (π(1),…,π(n)). The *full word* of π is π(−n)…π(−1)π(1)…π(n).
- Values are ordered −n < … < −1 < 1 < … < n. For a value v ≠ n, v⁺ denotes the next value in this order, so (−1)⁺ = 1.
- For α = (t,1,…,1), H_α consists of the π whose first t window entries are positive and increasing. We call positions ±1,…,±t the *block*. The *region* of a position i is 0 if |i| ≤ t, and i otherwise.
- **Definition (paper, §6.1).** H_α(231) is the set of π ∈ H_α with no *join pattern* (by Prop. 5.22 these are exactly the aligned elements, but the count only needs the definition). A join pattern is a triple of positions i < j < k in three different regions with j > 0, π(i) = π(k)⁺, and either j > t and π(j) > π(i), or 0 < j ≤ t and π(j) < π(k).
- **Lemma 4.2 (paper).** Cov(π) consists of the following:
  - [[i]] for π(i) = −1;
  - ((i j)) for 0 < i < j with π(i) = π(j)⁺;
  - ((−j i)) for 0 < i < j with π(−j) = π(i)⁺.

An **arc** of π is a pair of positions i < k with π(i) = π(k)⁺, that is, a value placed before its predecessor in the full word. Arcs come in mirror pairs: (i,k) ↔ (−k,−i). The only arc that is its own mirror is the one with π(i) = 1 and π(−i) = −1, which happens when −1 is in the window. Comparing with Lemma 4.2 term by term:
- [[i]] is the self-mirror arc;
- ((i j)) is an arc with both ends positive;
- ((−j i)) is an arc that crosses the centre, taken as the representative whose positive end is smaller.

So **|Cov(π)| = c(π) := the number of mirror classes of arcs.** This identity was also checked by computer for n ≤ 6.

Write H(n,t) = H_α(231) for α = (t,1,…,1) of n. For n = t it is the single element (1,…,t).

---

## Part A. A generating tree for H(n,t)

Every π ∈ H(n,t) has exactly one entry ±n. There are two cases.
- If +n sits in the block, it is π(t), since the block is increasing. We call such π a **root**.
- Otherwise ±n sits at a window position q > t.

**A1 (deletion and insertion).** Let σ be the window with the entry ±n removed (n−1 entries, same block size t). Let π be obtained from σ ∈ H(n−1,t) by inserting ±n at a window position q > t. Then:
- The patterns of π that do not use the values ±n are exactly the patterns of σ. The reason: positions keep their order and their block membership, and the successor relation among the other values does not change (n−1 was the top value and −(n−1) the bottom value).
- Consequently: deleting ±n from a non-root element of H(n,t) gives an element of H(n−1,t). And π is aligned if and only if no join pattern uses ±n.

**A2 (patterns through ±n).** Go through the roles ±n can play.
- n can be π(i) only with π(k) = n−1. Then j lies strictly between, and j > t would need π(j) > n, which is impossible. So 0 < j ≤ t, and by the region rule the positions of n and n−1 are outside the block. This gives:
  - **(C2)** there is such a pattern if and only if t ≥ 1, n−1 is at a window position > t, and n is to the left of the block (that is, −n is in the window).
- −n can only be π(k), with π(i) = −(n−1). A middle j ≤ t would need π(j) < −n, which is impossible. So:
  - **(C3)** there is such a pattern if and only if −(n−1) comes before −n and some position j > t lies strictly between them.
- n can be π(j) only at a positive position j > t, where the condition π(j) > π(i) always holds. So:
  - **(C1)** there is such a pattern if and only if some arc (i,k), not both ends in the block, has i < j < k.
- −n cannot be π(i) (it is nobody's successor), cannot be π(j) (this would need π(j) > π(i) at j > t, or a negative entry in the block), and n cannot be π(k).

**A3 (plus insertions: +n at window gap q, t+1 ≤ q ≤ n).** Here −n is on the left, so C2 and C3 cannot occur, and only C1 matters. Let S be the set of entries of σ at window positions ≥ q, and A their values.
- The gap is crossed by an arc exactly when some v ∈ A has v⁺ ∉ A (then v⁺ comes earlier). So the gap is free if and only if A is closed under v ↦ v⁺, that is, A is an upper interval {u,…,n−1}.
- If u < 0, then A would contain both −1 and 1, which is impossible because a window never holds both v and −v. So u ≥ 1, for every t.

So **the free gaps are q = n (the end), and the gaps whose suffix holds exactly the top values {n−ℓ,…,n−1}, where ℓ = n−q.** Call such an ℓ ≥ 1 a *good length* of σ, and let g(σ) be the number of good lengths.

**A4 (minus insertions: −n at window gap q, so n is at −q).** C1 cannot occur, since n is at a negative position. Three cases:
- **(a) n−1 is at a window position > t** (for t = 0: n−1 is positive anywhere). If t ≥ 1, C2 forbids every minus insertion. If t = 0, C3 allows only q = 1, because −(n−1) sits at a negative position.
- **(b) n−1 is in the block**, so n−1 = σ(t). Then −(n−1) is at −t, and C3 allows only q = t+1.
- **(c) −(n−1) is at window position p > t.** C3 allows every gap q = t+1,…,p (with −n before −(n−1)) and the gap q = p+1 directly after it. It forbids every later gap.

**A5 (change of cover number).** The only new arcs are the mirror pair (n before n−1) and (−(n−1) before −n). So c(π) = c(σ) + [n comes before n−1 in the full word]. Concretely:
- a plus insertion at q adds 1 exactly when n−1 is in the window at a position ≥ q;
- in case (a) with t = 0, the minus insertion adds 1;
- in case (b), the minus insertion adds 1;
- in case (c), the gaps q ≤ p add 0 and the gap q = p+1 adds 1.

**A6 (types and labels).** Call σ **type Y** if n−1 is positive and outside the block (case (a)), and **type X** otherwise (cases (b) and (c)). Define the label k(σ) as the number of children of σ. By A3 and A4 this is:
- for t ≥ 1: type Y has k = 1 + g; type X has k = 2 in case (b) and k = p − t + 2 in case (c);
- for t = 0: type Y has k = g + 2; type X has k = p + 2.

Now compute the children, using A3 to A5.
- **Type Y.** Every good suffix contains n−1, so it starts at a gap q ≤ p.
  - The end insertion adds 0 and gives a type-Y child whose good lengths are {1} ∪ {ℓ+1}, so its label is k+1.
  - The insertion at the i-th smallest good length ℓ_i adds 1 and gives a type-Y child whose good lengths are {ℓ′+1 : ℓ′ ≥ ℓ_i}. As i varies, these labels run through k, k−1, …, 2 when t ≥ 1, and through k, …, 3 when t = 0.
  - When t = 0 there is also the minus child at q = 1. It adds 1, has type X and has p′ = 1, so its label is 3.
- **Type X.** A type-X σ has no good length, because the top value n−1 is not positive outside the block.
  - The end insertion adds 0 and gives a type-Y child with good lengths {1}. Its label is 2 when t ≥ 1 and 3 when t = 0.
  - In case (c), the minus insertions at q = t+1,…,p add 0 and give type-X children with labels 3,…,k. The insertion at q = p+1 adds 1 and gives label k+1.
  - In case (b), the only minus child has q = t+1. It adds 1 and its label is 3 = k+1.

This yields the rules (the number in brackets is the change of c):

| t | parent | children |
|---|---|---|
| ≥ 1 | X_k | Y_2 (0), X_3,…,X_k (0), X_{k+1} (+1) |
| ≥ 1 | Y_k | Y_2,…,Y_k (+1), Y_{k+1} (0) |
| 0 | X_k | Y_3 (0), X_3,…,X_k (0), X_{k+1} (+1) |
| 0 | Y_k | X_3 (+1), Y_3,…,Y_k (+1), Y_{k+1} (0) |

The starting points are:
- t = 0, n = 1: (1) is Y_3 with c = 0, and (−1) is X_3 with c = 1.
- t ≥ 1, n = t: (1,…,t) is X_2 with c = 0.

**A7 (roots).** Let t ≥ 1 and π ∈ H(n,t) with π(t) = n. Deleting n gives a window σ with block size t−1.
- The block of σ is the block of π without the positions ±t, and the other positions correspond one to one, so patterns avoiding ±n correspond exactly.
- No pattern uses ±n. Indeed, n at position t can be neither π(i) (a middle j > t would need a value > n) nor π(j) (it would need n < π(k)). And −n at −t cannot be π(k), since a middle j > 0 would have to lie before −t.

So **roots correspond bijectively to H(n−1,t−1).** A root is type X (case (b)), so it has label X_2. By A5 its cover number is c(σ) + [σ is type Y in H(n−1,t−1)]: n at position t comes before n−1 exactly when n−1 is positive outside σ's block.

Hence for n > t ≥ 1, the multiset of (type, label, c) on H(n,t) is the image of H(n−1,t) under the rules, together with one X_2 for each σ ∈ H(n−1,t−1), with c(σ) raised by 1 when σ is type Y.

All of Part A (insertion sites, the change of c, the identity between covers and arcs) was checked against full enumeration of H(n,t) for n ≤ 6 and all t (`scripts/check_insertion.py`).

---

## Part B. The same tree on lattice paths

Let P(a,b) be the set of words with a letters E and b letters N, and let c(w) be the number of factors EN in w. Classically, Σ_{w∈P(a,b)} x^{c(w)} = Σ_k C(a,k)C(b,k) x^k. To see this, record the k E's that are followed by an N and the k N's that follow an E; these are two k-subsets, and they determine w.

Give w ∈ P(n−t, n+t) a type and a label:
- **type Y** if w ends in E. With r the length of the final E-run, the label is r+1 if t ≥ 1 and r+2 if t = 0;
- **type X** if w ends in N.
  - For t ≥ 1 the label is m+2, where m is the number of trailing N-runs of length 1. Count from the end over the N-runs that follow E-runs, and stop at the first longer run.
  - For t = 0 the label is 3+q, where q is the number of trailing E-runs of length 1, if some E-run has length ≥ 2; if every E-run has length 1, the label is 2+c(w).

**Operations (t ≥ 1).** Here w ∈ P(n−t,n+t) produces words in P(n+1−t,n+1+t).
- **X parent w (ends in N):**
  - wNE gives Y_2, adding 0;
  - wEN gives X_{k+1}, adding +1;
  - for m′ = 1,…,m: add one N to the (m′+1)-th N-run from the end (the leading N-run when m′ = m = c(w)) and one E to the last E-run. This gives X_{m′+2}, adding 0.
- **Y parent w = uNE^r:**
  - uNE^{r+1−s}NE^s for s = 1,…,r gives Y_{s+1}, adding +1;
  - uNNE^{r+1} gives Y_{r+2}, adding 0.
- **Roots:** the words ending in NN are exactly the words wNN with w ∈ P(n−t, n+t−2), which is level (n−1, t−1). Their label is X_2, and c(wNN) = c(w) + [w ends in E], matching A7.

**Operations (t = 0).** These are the same, except:
- the X parent's Y-child wNE is now Y_3;
- the X parent's zero children are obtained by lengthening the j-th E-run from the end (j = 1,…,k−2) and appending an N;
- a Y parent uNE^r has one more child, uNE^{r+1}N, which is X_3 and adds +1.

**Inverse maps.** Each word at the next level has exactly one parent.
- **t ≥ 1.**
  - A word ending in E: delete the N just before the final E-run, and one E.
  - A word ending in EN whose last E-run has length 1: delete the final EN.
  - A word ending in EN whose last E-run is longer: delete one E from the last E-run and one N from the (m′+1)-th N-run from the end. That run has length ≥ 2, or it is the leading run, whose length b − c ≥ 2t is positive.
  - A word ending in NN is a root.
- **t = 0.** The cases are the same, except that a word ending in NN loses its final N and one E from its last long E-run. Such a run always exists: if every E-run had length 1, the word would end in EN.

In each case the labels and c-changes agree with the table of A6. This is a direct check from the definitions. It was also verified by computer for t ≤ 3 and n ≤ t+6 (`scripts/pathtree.py`). The starting points agree:
- P(1,1) = {NE (Y_3, c = 0), EN (X_3, c = 1)};
- P(0,2t) = {N^{2t}} (X_2, c = 0).

---

## Conclusion

Use induction on t and then on n. The multiset of (type, label, c) on H(n,t) equals the multiset on P(n−t, n+t):
- for t = 0, by the t = 0 tree;
- for t ≥ 1, by the tree together with the roots, which only need (type, c) at level (n−1, t−1).

Forgetting type and label, c_α(x) = Σ_{w∈P(n−t,n+t)} x^{c(w)} = Σ_k C(n−t,k) C(n+t,k) x^k. At x = 1 this gives |H_α(231)| = C(2n, n−t). ∎

The brute-force check of the final formula for n ≤ 6 and all t ≤ n is in `scripts/check_formula.py`; it uses `scripts/lst.py`, which encodes the pattern definition and Lemma 4.2 literally.

## Lean proof

The folder `lean/` is a Lake project (Lean 4.36.0, Mathlib v4.36.0; `lake exe cache get`, then `lake build`). Ten files, 4,115 lines, no `sorry`. The headline theorem is in `TB/Cox.lean`:

```lean
theorem fang_muhle_novelli_conjecture_7_2 {n t : ℕ} (hn : 1 ≤ n) (ht : t ≤ n) (k : ℕ) :
    ((PaperHc n t).filter (fun w => (Cov n (Fw n w)).ncard = k)).card =
      (n - t).choose k * (n + t).choose k
```

`#print axioms` gives `[propext, Classical.choice, Quot.sound]`.

**What the definitions say.** Everything is defined as in Sections 3, 4, 5.1 and 6.1 of the paper, in the permutation representation of H_n.
- *Signed permutations.* `SPf n P`: P permutes ±[n] with P(−i) = −P(i) (extended to ℤ by the identity). π is also given by its window w = (π(1),…,π(n)); `Fw n w` is the permutation with window w, and `Fw_inj`, `Fw_surj` show that this is a bijection between windows and signed permutations.
- *Simple reflections and reflections.* `Sset n` = {[[1]], ((i i+1)) : 1 ≤ i < n}, where [[i]] exchanges i and −i and ((x y)) exchanges the values x and y (and −x and −y). `Tset n` is the set of reflections as Note 4.1 lists them: [[i]], ((i j)) and ((−j i)) for 0 < i < j ≤ n.
- *Length.* `len n P` is the Coxeter length: the length of a shortest word in `Sset n` whose product is P.
- *Inversions and cover inversions (Section 3.3).* `Inv n P` = {t ∈ T : ℓ(Pt) < ℓ(P)}, and `Cov n P` = {t ∈ Inv(P) : sP = Pt for some s ∈ S}.
- *Parabolic quotient.* `Jset n t` is J_α for α = (t,1,…,1): s_{p_1},…,s_{p_{r−1}} for the partial sums p_i, plus s₀ when α is split (t = 0). `Hpar n t P` says that P has no right descent at a generator of S ∖ J_α: ℓ(Ps) > ℓ(P). This is the paper's own equivalent definition of the quotient (Section 5.1: W^J = {w : ℓ(ws) > ℓ(w) for all s ∈ J}), applied with J = S ∖ J_α as the paper does.
- *H_α(231) (Section 6.1).* `PaperHc n t` is the set of windows in H_α with no join pattern. The join pattern (`JoinPatF`) is Definition 5.21 word for word, over positions −n ≤ i < j < k ≤ n in three different regions, with "π(k)⁺" the next value in ±[n] (so (−1)⁺ = 1). By the paper's definition H_α(231) is this set; Prop. 5.22 (these are the aligned elements) is not needed.

**What is proved on the way** (`TB/Cox.lean`).
- `len_eq`: the Coxeter length equals the number of inversions (pairs i < j in ±[n] with i + j ≥ 0 and π(i) > π(j)). A simple reflection acting on values changes this count by exactly 1 (`flipL`), the identity is the only element with no left descent (`no_descent_id`), and lengths of inverses agree (`len_inv`).
- `Cov_card` (Lemma 4.2 for covers): |Cov(π)| is the number `PCov n w` of i with π(i) = −1, pairs 0 < i < j with π(i) = π(j) + 1, and pairs with π(−j) = π(i) + 1. The cover inversions are exactly the reflections exchanging the positions of a⁺ and a when a⁺ stands before a (`Cov_eq`).
- `Hpar_iff` (Lemma 5.2): for t ≤ n, π ∈ H_α if and only if π increases on the block, π(i) < π(j) for −t ≤ i < j ≤ t, i, j ≠ 0 (`BlockIncF`).

The earlier statement `fang_muhle_novelli_conj_7_2` (in `TB/F.lean`, with `BlockIncF` and `PCov` in place of the parabolic quotient and the cover inversions) is kept as a lemma.

**Reading of "π(k)⁺".** In Definition 5.21 the successor has to skip 0. With ordinary +1 in the pattern the formula already fails for some n ≤ 4 (checked by computer). In Lemma 4.2 the two readings give the same count on signed permutations, because 1 and −1 are never both in the window; the Lean file proves this (`PCov_eq`).

**Route.**
- `TB/A.lean`, `TB/B.lean`: a list model. The full word is split into four tagged parts (left outside, block negative, block positive, right outside), and the join pattern becomes a condition on 3-element sublists. Inserting ±n into an element of H(n−1,t) and the roots "n at position t" ↔ H(n−1,t−1) are described exactly (Part A of the proof above).
- `TB/C.lean`: the children of each element and their (type, label, c) data: the generating tree of Part A.
- `TB/Ar.lean`, `TB/Ar2.lean`, `TB/D.lean`: instead of the path bijection of Part B, explicit closed forms for the number of elements of each (type, label, c), proved to satisfy the same recursion (partial sums by downward induction and Pascal's rule), then the count theorem by induction on n.
- `TB/E.lean`: the formula in the list model (`conj72`).
- `TB/F.lean`: the position-based pattern, block and cover-count definitions, and their equivalence with the list model (`full_eq`, `aligned_iff`, `blockInc_iff`, `PCov_eq`, `PaperH_eq`).
- `TB/Cox.lean`: reflections, length, (cover) inversions and the parabolic quotient as above, the bridges `len_eq`, `Cov_card`, `Hpar_iff`, and the headline theorem.
- `TB/G.lean`: as a check on the definitions themselves, Lean's kernel evaluates (`decide +kernel`, not `native_decide`) the whole cover table of `PaperH n t` by `PCov` (the computable forms; the Coxeter-length forms are equal to them by the theorems above) and compares it with C(n−t,k)·C(n+t,k) for every n ≤ 3 and t ≤ n.

## Scripts
- `scripts/lst.py`: enumerates H(n,t) from the join-pattern definition, and counts covers by Lemma 4.2.
- `scripts/check_formula.py`: checks the conjectured formula, n ≤ 6.
- `scripts/check_insertion.py`: checks A3 to A5 and covers = arc classes against enumeration, n ≤ 6. It caches in /tmp.
- `scripts/pathtree.py`: checks the path labels, the operations, the inverse maps and the roots of Part B.
