# Average size of simultaneous core bipartitions for coprime s and t (Fayers, Conjecture 4.8)

**AI-assisted proof (Claude)**

## The question

M. Fayers, *Simultaneous core multipartitions*, European J. Combin. 76 (2019) 138–158, arXiv:1709.00079, Conjecture 4.8:

> Suppose 0 ≤ a < s ≤ t, and that s and t are coprime. Then the average size of a bipartition in C(s | 0,a) ∩ C(t | 0,a) equals ((s − 1)(t − 1)(s + t − 2a + 1) − 2a² + 2a)/12.

Here (λ, μ) has size |λ| + |μ|. For a = 0 this is Armstrong's conjecture (proved by Johnson, and by Wang), because C(s | 0,0) ∩ C(t | 0,0) = {(λ, λ) : λ an (s,t)-core}.

## Result

**Theorem.** Conjecture 4.8 is true.

The number of bicores, |C(s | 0,a) ∩ C(t | 0,a)| = (s + t − a − 1)! / (a! (s − a)! (t − a)!), is Fayers' Theorem 4.5 in the same paper and is not claimed here; the proof below rederives it on the way. (The case s = t forces s = t = 1 and a = 0, where the set is {(∅, ∅)} and the formula gives 0.)

## Proof

Notation: B^λ = {λ_i − i : i ≥ 1} is the beta-set of λ (charge 0). For an s-core λ, the s-set x : Z/s → Z is given by x(r) = the least element of the class r that is not in B^λ. Then B^λ = {y : y < x(y mod s)}, Σ_r x(r) = Σ_{r=0}^{s−1} r = s(s−1)/2, and

  (GKS) 2s|λ| = Σ_r x(r)² − Σ_{r=0}^{s−1} r²

(Garvan–Kim–Stanton; this is `size_of_maya` in our Lean library). Also write Var(x) = s Σ x(r)² − (Σ x(r))² = Σ_{r<r'} (x(r) − x(r'))². Then (GKS) gives

  |λ| = Var(x)/(2s²) − (s² − 1)/24.  (1)

### Step 1. The bicores as (λ, S)

Let 1 ≤ a < s ≤ t. By Fayers' Proposition 2.7(2) with e = (−a) mod s = s − a and e = (−a) mod t = t − a, the pair (λ, μ) lies in C(s | 0,a) ∩ C(t | 0,a) exactly when

  B^λ − a ⊆ B^μ ⊆ (B^λ + s − a) ∩ (B^λ + t − a).

Put S = (B^μ + a) \ B^λ. Then B^μ + a = B^λ ∪ S, and S ⊆ (B^λ + s) ∩ (B^λ + t). By comparing charges, |S| = a. The two containments also force λ to be an s-core and a t-core: if y ∈ B^λ, then y − a ∈ B^μ ⊆ B^λ + s − a, so y − s ∈ B^λ, and the same holds with t. Conversely, take any (s,t)-core λ and any a-set S of non-beads w with w − s ∈ B^λ and w − t ∈ B^λ. Then B^μ := (B^λ ∪ S) − a is a beta-set of charge 0 and satisfies both containments (use B^λ ⊆ B^λ + s and B^λ ⊆ B^λ + t). So the bicores correspond exactly to pairs (λ, S), where λ is an (s,t)-core and S is an a-subset of

  M(λ) = {w ∉ B^λ : w − s ∈ B^λ, w − t ∈ B^λ}.

For a = 0 the statement is Armstrong's (μ = λ), and the argument below also covers it.

### Step 2. (s,t)-cores as compositions (Johnson's lattice points, rotation form)

Since gcd(s,t) = 1, the classes r_i = i·t (i = 0, …, s−1) run through Z/s. Let λ be an s-core with s-set x, and put X_i = x(r_i). The partition λ is a t-core exactly when B^λ − t ⊆ B^λ. It is enough to test the top bead x(r) − s of each class r: we need x(r) − s − t < x(r − t). Both sides are congruent mod s, so this is the same as x(r) ≤ x(r − t) + t, for all r. So X_{i+1} − X_i ≤ t (indices mod s). Since X_{i+1} − X_i ≡ t (mod s), we can write

  X_{i+1} − X_i = t − s k_i,  with k_i ≥ 0 and Σ_i k_i = t

(the sum of the differences around the cycle is 0). So k = (k_0, …, k_{s−1}) is a weak composition of t into s parts.

Conversely, take any weak composition k of t into s parts. The x that have these differences and satisfy x(r) ≡ r are X_i = c + Σ_{j<i}(t − s k_j) with c ≡ 0 (mod s). The normalisation Σ x = s(s−1)/2 fixes

  c = Σ_j (s − 1 − j) k_j − (t − 1)(s − 1)/2,

which is an integer because s and t are not both even. So k comes from an (s,t)-core (by `exists_ptn_of_sset`) exactly when c ≡ 0 (mod s).

Let ρ be the cyclic rotation (ρk)\_j = k\_{j+1}. A short computation shows that c(ρk) = c(k) + t − s k_0 ≡ c(k) + t (mod s). Since t is a unit mod s, every rotation orbit has exactly s elements, and exactly one of them satisfies c ≡ 0. So:

  **(s,t)-cores ↔ rotation orbits of weak compositions of t into s parts,**

and the core is read off from the representative with c ≡ 0. This recovers the count binom(s+t−1, s−1)/s. It is a form of Johnson's lattice-point description.

### Step 3. The marked set and the size of μ

Let w ∈ M(λ) lie in class r. Then w ∉ B^λ and w − s ∈ B^λ, so w = x(r). The condition w − t ∈ B^λ says x(r) − t < x(r − t). If r = r_{i+1}, this reads X_{i+1} − X_i < t, i.e. k_i ≥ 1. So the elements of M(λ) are the x(r_{i+1}) with k_i ≥ 1, and the bicores correspond to

  **pairs (k, A): k a weak composition of t into s parts with c(k) ≡ 0, and A an a-subset of supp(k) = {i : k_i ≥ 1},**

with S = {x(r_{i+1}) : i ∈ A}. Adding the bead x(r) to an s-core raises x(r) by s. Shifting by −a gives the s-set of μ: y(j) = x′(j + a) − a, where x′ = x + s·1_{A′} and A′ = {r_{i+1} : i ∈ A}. Applying (GKS) to y, and using Σ x = s(s−1)/2, gives

  |μ| = |λ| + Σ_{r∈A′} x(r) + a(1 − a)/2.  (2)

### Step 4. Averaging over rotations

Rotation acts on pairs (k, A) by rotating both, and every orbit again has exactly one member with c ≡ 0. Write X̄ = (s − 1)/2 for the mean of X. By (1) and (2),

  |λ| + |μ| = 2 Var(X)/(2s²) − (s² − 1)/12 + Σ_{i∈A} (X_{i+1} − X̄) + a(s − 1)/2 + a(1 − a)/2.

Var(X) and the differences X_{i+1} − X̄ depend only on the differences t − s k_j. So the right-hand side is a function F(k, A), defined for **all** pairs, that does not change under rotation. Hence the average over the bicores equals the average of F over all pairs (k, A) with A ⊆ supp(k), |A| = a.

Choosing A first (C(s,a) ways) and then k = k′ + 1_A, with k′ any weak composition of n := t − a into s parts, gives C(s,a)·binom(n+s−1, s−1) pairs. Dividing by s gives the count (Fayers' Theorem 4.5).

Let A be a uniform random a-subset and k′ an independent uniform random composition, so k = k′ + 1_A. The known moments are:
- Uniform compositions: E k′_l = n/s, Var k′_l = n(n+s)(s−1)/(s²(s+1)), and Cov(k′_l, k′_m) = −n(n+s)/(s²(s+1)) for l ≠ m.
- Hypergeometric: for a block of g positions, Var|A ∩ block| = g(s−g)a(s−a)/(s²(s−1)).

*First term.* For a block of g consecutive steps, the difference of X across it is D_g = gt − s K_g, where K_g is the sum of k over the block. Its mean is 0 (E k_l = t/s), so E D_g² = s² Var K_g = s²·g(s−g)[n(n+s)/(s²(s+1)) + a(s−a)/(s²(s−1))]. Summing over the s(s−1)/2 pairs of positions, and using Σ_{g=1}^{s−1} g(s−g) = s(s²−1)/6, gives

  E Var(X) = (s²/12)[(s−1) n(n+s) + (s+1) a(s−a)].

By (1), E|λ| = [(s−1)n(n+s) + (s+1)a(s−a) − (s²−1)]/24. For a = 0 this is Armstrong's (s−1)(t−1)(s+t+1)/24.

*Second term.* By rotation symmetry, E Σ_{i∈A}(X_{i+1} − X̄) = a·E[X_1 − X̄ | 0 ∈ A]. Given 0 ∈ A, the means of the steps t − s k_l are a − s for l = 0 and (s − a)/(s − 1) for l ≠ 0. Then

  s·E[X_1 − X̄ | 0 ∈ A] = Σ_j E[X_1 − X_j] = (a − s) − ((s−a)/(s−1))·Σ_{m=1}^{s−2} m = −s(s − a)/2.

So the second term is −a(s − a)/2, which cancels exactly against a(s−1)/2 + a(1−a)/2.

*Total.* The average of |λ| + |μ| is

  [(s−1)(t−a)(t−a+s) + (s+1)a(s−a) − (s² − 1)]/12,

which expands to ((s−1)(t−1)(s+t−2a+1) − 2a² + 2a)/12, Fayers' formula. ∎

## Computer checks (not part of the proof)

- `checks/comp48.py` builds every bicore from the model of Steps 2–3 for all coprime 2 ≤ s < t, s ≤ 7, t ≤ 12, and every a (121 cases). For each one it builds λ and μ, checks Fayers' containment conditions (for s ≤ 5, t ≤ 8) and the size identity (2), and compares the exact average and the count with the formulas. There are no mismatches.
- `checks/brute48.py` (with `c.py`) works independently of the proof. It lists all (s,t)-cores, tests every pair with Fayers' Proposition 2.7 conditions, and computes the exact average. All 31 cases with (s²−1)(t²−1)/24 ≤ 40 agree with Conjecture 4.8, and the counts agree with the formula above.
- The identity between the two forms of the final formula was checked with sympy (difference 0).

## Earlier claims

None found (27 Dec 2026). Searched:
- GitHub repository, code and issue search ("1709.00079", Fayers, bicores, "core multipartitions", "simultaneous core");
- Z. He's catalogue;
- DataCite and Zenodo ("core multipartitions", bicores, "simultaneous core" with bipartition or multipartition, Fayers);
- the web.

The only new related paper found is Gerber–Norton, arXiv:2609.03738 (Sept 2026), on generating functions of cores of charged multipartitions. It does not treat simultaneous cores or averages. The published European J. Combin. version (its Section 4) was not read; arXiv v2 states the conjecture as open.

Ingredients: Fayers' Proposition 2.7 and the Garvan–Kim–Stanton size formula. Steps 1 to 3 are essentially Fayers' own proof of his Theorem 4.5 (the count), which encodes the bicores as cyclic sequences of a letters B, s − a letters D and t − a letters R; our pairs (k, A) up to rotation are the same objects. Step 2 is also Johnson's lattice-point description of (s,t)-cores (P. Johnson, *Lattice points and simultaneous core partitions*, EJC 25(3) 2018), in rotation form; V. Wang (2016) also used compositions and sums for Armstrong's conjecture. What is new here is the average: the size identity (2) and the averaging of Step 4.

## Status

Companion: Conjectures 4.6 and 4.7 of the same paper are proved, also completely in Lean, in [simultaneous-core-bipartitions-average-size](../simultaneous-core-bipartitions-average-size/writeup.md). Together the two settle Fayers' Conjectures 4.6, 4.7 and 4.8.

- **Proved:** Conjecture 4.8. (The count is Fayers' Theorem 4.5.)
- **Lean:** complete. `fayers_conjecture_4_8` in `lean/Fayers/Conj48.lean` states the whole conjecture from Fayers' own content definition of cores (`IsCore`), with nothing assumed. See "Lean check" below.

## Lean check

Lean 4.36.0 with Mathlib v4.36.0. `lake build` succeeds; `Check.lean` prints only the standard axioms (propext, Classical.choice, Quot.sound) for `fayers_conjecture_4_8`; no `sorry`. It takes s ≤ t as Fayers does; the case s = t forces s = t = 1 and a = 0, where the only bicore is the empty pair, and the main work is `fayers_4_8` for s < t.

```lean
theorem fayers_conjecture_4_8 (s t a : ℕ) (hst : s ≤ t) (hcop : Nat.Coprime s t) (ha : a < s) :
    ∃ T : Finset (Ptn × Ptn), (∀ p, p ∈ T ↔ IsCore s 0 a p ∧ IsCore t 0 a p) ∧ 0 < T.card ∧
      12 * ∑ p ∈ T, ((p.1.size : ℤ) + p.2.size) =
        (((s : ℤ) - 1) * ((t : ℤ) - 1) * ((s : ℤ) + t - 2 * a + 1) - 2 * (a : ℤ) ^ 2 + 2 * a)
          * T.card
```

`IsCore s c d (λ, μ)` is Fayers' definition: no other bipartition has the same (s | c, d)-content, where the content is the multiset of residues j − i + c (mod s) over the nodes (i, j) of λ, plus j − i + d over the nodes of μ (`Content.lean`). So the statement says: the set of bipartitions that are both (s | 0, a)- and (t | 0, a)-cores is finite and nonempty, and its average |λ| + |μ| is Fayers' formula.

How the Lean proof goes, reusing the 4.6/4.7 library: Proposition 2.7 (proved there from the content definition) turns both conditions into s-set conditions. With x, y the s-sets of λ, μ, the s-condition is y(j) = x(j+a) − a + s·v(j) with v a 0/1 vector of sum a, and the t-condition becomes y(j) ≤ x(j+a−t) − a + t (`coreT_iff`; the cases a = 0 and a ≥ 1 are separate). Then u(j) = (y(j) − x(j+a−t) + a − t)/s is a negated weak composition of t − a, and the pair (x, y) is a "raw solution" for the steps a − t and a, exactly as for Conjecture 4.6 with the first 0/1 family replaced by negated compositions (`cond48_iff`). The general averaging theorem `assemble` (the s-to-1 parametrisation, which needs gcd(s, t) = 1, and the variance form of the size formula) and the second-moment identities for compositions and 0/1 vectors (`kappa_Comp`, `kappa_U01`) then give the formula. The whole library is in `lean/` (about 3,160 lines; `Conj48.lean` is 192 of them).
