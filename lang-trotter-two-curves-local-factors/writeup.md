# Local factors of the Lang–Trotter constant for two elliptic curves

**AI-assisted proof (Claude)**

**Source.** A. Akbary and J. Parks, *On the Lang–Trotter conjecture for two elliptic curves*, [arXiv:1711.00176](https://arxiv.org/abs/1711.00176) (v2, Nov 2017); Ramanujan J. (2018), doi:10.1007/s11139-018-0050-7. Conjecture 1.9 (equivalently Conjecture 7.1).

## The question

For a prime ℓ and integers t, u set m(t,u;ℓ^k) = #{A ∈ M₂(ℤ/ℓ^k) : tr A = t, det A = u}, and

  S\_k = S(t₁,t₂;ℓ^k)/ℓ^{5k−5},  S(t₁,t₂;ℓ^k) = Σ\_{u ∈ (ℤ/ℓ^k)^*} m(t₁,u;ℓ^k) m(t₂,u;ℓ^k).

The local factor is c\_ℓ(t₁,t₂) = lim S\_k / ((ℓ−1)³(ℓ+1)²) (their Theorem 1.4). With α = max{ν\_ℓ(t₁+t₂), ν\_ℓ(t₁−t₂)} and t₁ ≠ ±t₂, Conjecture 1.9 says, for ℓ > 2 and ℓ ∤ t₁t₂,

- α = 0: lim S\_k = ℓ²(ℓ³ − ℓ² − 2ℓ − 2);
- α ≥ 1: lim S\_k = [ℓ²(ℓ⁴ − 2ℓ² − 3ℓ − 1) − ℓ^{2−2α}(ℓ² + ℓ + 1)]/(ℓ + 1),

and gives two values for ℓ = 2. The authors found these by computer (SAGE plus rational interpolation). As far as we can tell they are still unproved: Chen–Jones–Serban (arXiv:2006.11269, Ramanujan J. 2022) still describe the two-curve local factors as the difficult step.

## Result

**Theorem.** Conjecture 1.9 holds as stated.
1. Let ℓ be an odd prime, t₁, t₂ integers with ℓ ∤ t₁t₂ and t₁ ≠ ±t₂. Then for every k ≥ α + 1 (every k ≥ 1 when α = 0), S\_k equals the conjectured value. So S\_k is constant from k = α + 1 on, as the authors' Remark 1.10(i) observed.
2. Let ℓ = 2, and let 2 | (t₁, t₂) and 4 ∤ (t₁, t₂) (the paper's condition on the gcd: both traces even, not both divisible by 4). If α = 1 then S\_k = 15 for k ≥ 3. Otherwise α ≥ 3, and S\_k = 103/6 − 7/(3·2^{2α−3}) for k ≥ α + 3. (Computed: the same values already hold for k ≥ 2 when α = 1 and for k ≥ α + 1 when α ≥ 3; scripts/pair\_sums.py.) Dividing by (ℓ−1)³(ℓ+1)² = 9 gives the two printed values of c₂.

**Status.** Proved, and checked in full in Lean 4 with Mathlib (both parts), starting from the paper's own definition of m(t,u;ℓ^k) as a count of matrices; standard axioms only. The hand proof below cites the Gekeler / Castryck–Hubrechts count (the paper's Theorem 4.1); the Lean proof does not, since it proves the needed form of that count itself. Details at the end.

## Proof

**Lemma 1 (Gekeler; Castryck–Hubrechts; the paper's Theorem 4.1).** For odd ℓ, m(t,u;ℓ^k) = ℓ^{2k} ρ\_k(d) with d = (t² − 4u)/4, where, writing j = ν(d) and χ for the Legendre symbol of d/ℓ^j, and λ = 1 + 1/ℓ:
- j < k even, χ = +1: ρ = λ;
- j < k even, χ = −1: ρ = λ − 2ℓ^{−j/2−1};
- j < k odd: ρ = λ − λℓ^{−(j+1)/2};
- d ≡ 0 mod ℓ^k: ρ = λ − ℓ^{−⌊k/2⌋−1}.

(Also checked by brute force for ℓ = 3, 5, 7 and k ≤ 5, scripts/q.py.) Write ρ = λ − ε, so ε ≥ 0 and ε = 0 exactly on unit squares and on nonzero even-valuation "square" classes.

**Set-up.** Put c\_i = t\_i²/4 (units, squares) and x = c₁ − u. Then m(t₁,u) = ℓ^{2k}ρ(x) and m(t₂,u) = ℓ^{2k}ρ(x − δ) with δ = c₁ − c₂ = (t₁ − t₂)(t₁ + t₂)/4. Since ℓ ∤ 2t₁, ℓ cannot divide both t₁ ± t₂, so ν(δ) = α. The condition "u is a unit" is x ∈ X := {x : x ≢ c₁ mod ℓ}, |X| = (ℓ−1)ℓ^{k−1}. Hence

  S\_k = ℓ^{5−k} Σ\_{x∈X} ρ(x)ρ(x−δ) = ℓ^{5−k} [ |X|λ² − λ(A + B) + C ],

with A = Σ\_X ε(x), B = Σ\_X ε(x−δ), C = Σ\_X ε(x)ε(x−δ).

**Step 1: removing the restriction to X.** If x ≡ c₁ mod ℓ then x is a unit square (Hensel, ℓ odd), so ε(x) = 0; likewise x − δ ≡ c₂ is a unit square. So A, B, C are the same sums over all of ℤ/ℓ^k.

**Step 2: A = B = ℓ^{k−1}.** A matrix with trace t is (t/2)I + [[a, b], [c, −a]], and its determinant is t²/4 − a² − bc, so m(t,u;ℓ^k) = #{(a,b,c) : a² + bc ≡ d}, i.e. ρ(d) = ℓ^{−2k}#{(a,b,c) mod ℓ^k : a² + bc ≡ d}. Summing over d, Σ\_x ρ(x) = ℓ^{−2k}·ℓ^{3k} = ℓ^k. So Σ ε = λℓ^k − ℓ^k = ℓ^{k−1}, and B is the same sum shifted.

**Step 3: tails.** For 1 ≤ m ≤ k, T\_m := Σ\_{ℓ^m | x} ε(x) = ℓ^{k−m}·ℓ^{−⌊m/2⌋−1}: the number of triples mod ℓ^k with a² + bc ≡ 0 mod ℓ^m is ℓ^{3(k−m)}·ℓ^{2m}ρ\_m(0), so Σ\_{ℓ^m|x}ρ(x) = ℓ^{k−m}ρ\_m(0), and there are ℓ^{k−m} such x. In particular T₁ = ℓ^{k−2}, and Σ over nonsquare units of ε is (ℓ−1)ℓ^{k−2}, consistent with Step 2.

For a unit w let N(w) = #{a mod ℓ : χ(a) = χ(a − w) = −1} = (ℓ − 3 + χ(w) + χ(−w))/4 (standard Jacobi-sum count, using Σ\_a χ(a(a−w)) = −1).

**Step 4: C when α = 0.** Nonzero terms need each of x, x − δ to be a nonsquare unit or divisible by ℓ; both divisible is impossible.
- both nonsquare units: ℓ^{k−1}N(δ)·(2/ℓ)²;
- ℓ | x: x − δ ≡ −δ, so ε(x−δ) = (2/ℓ)[χ(−δ) = −1]; summing ε(x) over ℓ | x gives T₁ = ℓ^{k−2};
- ℓ | x − δ: symmetric, (2/ℓ)[χ(δ) = −1]·ℓ^{k−2}.
Since 2[χ = −1] = 1 − χ, C = ℓ^{k−3}[(ℓ − 3 + χ(δ) + χ(−δ)) + (1 − χ(δ)) + (1 − χ(−δ))] = ℓ^{k−3}(ℓ − 1): the dependence on δ cancels. Then
S\_k = ℓ^{5−k}[(ℓ−1)ℓ^{k−1}λ² − 2λℓ^{k−1} + (ℓ−1)ℓ^{k−3}] = ℓ²(ℓ³ − ℓ² − 2ℓ − 2).

**Step 5: C when α ≥ 1, k ≥ α + 1.** Write δ = ℓ^α w, w a unit, and split by j = ν(x).
- j < α: ν(x−δ) = j and the unit parts agree mod ℓ, so ε(x−δ) = ε(x). This gives A₁ = Σ\_{j<α odd} (ℓ−1)ℓ^{k−j−1}·λ²ℓ^{−j−1} + Σ\_{j<α even} ((ℓ−1)ℓ^{k−j−1}/2)·4ℓ^{−j−2}.
- j > α: ν(x−δ) = α with unit part ≡ −w, so ε(x−δ) = e\_α(−w) is fixed and the sum is e\_α(−w)·T\_{α+1}. Symmetrically, ν(x−δ) > α gives e\_α(w)·T\_{α+1}. Here e\_α(v) is ε at valuation α with unit part v.
- ν(x) = ν(x−δ) = α: x = ℓ^α a with a, a − w units; each residue class of a mod ℓ carries ℓ^{k−α−1} values of x.
  - α odd: e\_α = λℓ^{−(α+1)/2} for every unit part, so this gives (ℓ−2)ℓ^{k−α−1}λ²ℓ^{−α−1}, and the two tail terms give 2λℓ^{−(α+1)/2}·ℓ^{k−α−1−(α+1)/2−1} = 2λℓ^{k−2α−3}.
  - α even: e\_α(v) = 2ℓ^{−α/2−1}[χ(v) = −1], so this gives ℓ^{k−α−1}N(w)·4ℓ^{−α−2} = ℓ^{k−2α−3}(ℓ − 3 + χ(w) + χ(−w)), and the two tail terms give ℓ^{k−2α−3}((1 − χ(−w)) + (1 − χ(w))). Together ℓ^{k−2α−3}(ℓ − 1), again independent of w.

So C = A₁ + ℓ^{k−2α−3}(ℓ−1) for α even and C = A₁ + 2λℓ^{k−2α−3} + (ℓ−2)λ²ℓ^{k−2α−2} for α odd. Summing the geometric series in A₁ (α = 2m and α = 2m+1) and putting C into S\_k = ℓ^{5−k}[(ℓ−1)ℓ^{k−1}λ² − 2λℓ^{k−1} + C] gives exactly [ℓ²(ℓ⁴ − 2ℓ² − 3ℓ − 1) − ℓ^{2−2α}(ℓ² + ℓ + 1)]/(ℓ + 1); scripts/proof\_check.py does this algebra symbolically in ℓ and m (difference 0). ∎

## Proof for ℓ = 2 (Part 2)

Write t\_i = 2s\_i. A matrix of trace 2s is sI + [[a,b],[c,−a]], and its determinant is s² − a² − bc. So m(2s,u;2^k) = Q\_k(s² − u), where Q\_k(d) = #{(a,b,c) mod 2^k : a² + bc ≡ d}. Put ρ = Q\_k/2^{2k} = 3/2 − ε. Facts used, all from the ℓ = 2 part of the paper's Theorem 4.1 (D = 4d, so n = ν(d) + 2), also checked by brute force (scripts/q2.py, k ≤ 8), and proved directly in the Lean files (by splitting the triples by the parity of b and c, and counting square roots of odd numbers mod 2^k):
- (O) for odd d, ρ(d) depends only on d mod 8: ε = 0, 3/4, 1/2, 3/4 for d ≡ 1, 3, 5, 7;
- (V) ν(d) = 1 gives ρ = 3/4;
- (R) scaling: ε\_{k+2}(4d) = ε\_k(d)/2 for every d mod 2^k. Each case of the formula carries the factor 2^{−n/2} or 2^{−k/2}, so raising n and k by 2 halves ε.

Two elementary identities, valid for any ℓ: Σ\_d ρ\_k(d) = ℓ^k, and Σ\_{d ≡ e mod ℓ^j} ρ\_k(d) = ℓ^{k−3j}Q\_j(e) (reduce the triples mod ℓ^j). Here x = s₁² − u, δ = s₁² − s₂², and u odd ⇔ x ≢ s₁² mod 2.

**α = 1.** Exactly one s\_i is odd; by symmetry take s₁ odd and s₂ even. Then x runs over the even residues, and δ ≡ 1 or 5 mod 8 is odd. By (O), ρ(x − δ) depends only on x mod 8, so
S\_k = 2^{5−k} Σ\_{c ∈ {0,2,4,6}} ρ(c − δ)·2^{k−9}Q₃(c) = (1/16) Σ\_c Q₃(c)ρ(c − δ) = 15
for both values of δ mod 8.

**α ≥ 3.** Both s\_i are odd, so x runs over the even residues and ν(δ) = ν(s₁ − s₂) + ν(s₁ + s₂) = α. Values x ≡ 2 mod 4 have ν(x) = ν(x − δ) = 1, so by (V) they contribute 2^{k−2}·9/16. For x = 4y, (R) gives ρ\_k(4y) = 3/2 − ε\_{k−2}(y)/2; with Σε\_{k−2} = 2^{k−3} these values contribute (3/2)2^{k−2} + G\_{k−2}(δ/4)/4. Here G\_m(β) := Σ\_{y mod 2^m} ε(y)ε(y − δ), which depends on ν(δ) = β and on δ's unit part. Writing G\_m = 2^m g,

  S\_k = 33/2 + 2g(α − 2).

*Recursion.* For β ≥ 3: odd y have y − δ ≡ y mod 8, giving 2^{m−3}(0 + 9/16 + 1/4 + 9/16) = 2^{m−3}·11/8. Values y ≡ 2 mod 4 give 2^{m−2}·9/16. Values y = 4z give G\_{m−2}(β − 2)/4 by (R). So g(β) = 5/16 + g(β − 2)/16.

*Base.* The cases ν(δ) = 0, 1, 2 reduce, by (O), (V), (R) and the class-sum identity, to finite sums over residues mod 8 (scripts/two\_proof.py lists each term). For every odd unit part they give g(0) = 1/4, g(1) = 3/16 and g(2) = 19/64.

The recursion with this base gives g(β) = 1/3 − 7/(3·4^{β+1}). Hence S\_k = 33/2 + 2/3 − 14/(3·4^{α−1}) = 103/6 − 7/(3·2^{2α−3}). This holds once every level met in the recursion is at least 3, which k ≥ α + 5 guarantees. ∎

**A shorter route for α ≥ 3 (the one used in Lean).** Put R\_m(w) = Σ\_{x mod 2^m} Q\_m(x)Q\_m(x − w). For w ≢ 0 with ν(w) = j,

  R\_m(w) = 32^m f(j),  f(0) = 1,  f(j) = 13/12 − 7/(12·4^j) for j ≥ 1,

proved (in Lean) for m ≥ j + 3, and computed to hold for every m > j (m ≤ 12; scripts/pair\_sums.py). Proof: for 4 | w, split x by its class mod 4. On x ≢ 0 mod 4 both factors depend only on x mod 8 (facts (O), (V)); on x = 4z fact (R), in the form Q\_m(4z) = 3·4^{m−1} + 8Q\_{m−2}(z), turns the sum into a multiple of R\_{m−2}(w/4) plus known terms. This gives f(j) = 65/64 + f(j − 2)/16 for j ≥ 3 and f(2) = 63/64 + f(0)/16. For j = 0 and j = 1, every term has one factor that depends only on x mod 8 (after the shift x → x + w in half of the terms), and Σ\_x Q\_m(x)H(x mod 8) = 8^{m−3} Σ\_{A,B,C mod 8} H(A² + BC) reduces the sum to a finite one (scripts/class\_sums\_mod8.py). Finally, when both s\_i are odd, u odd ⇔ x even, 8 | δ, and the odd x contribute 2^{m−3}·16^{m−1}·70, so

  S\_k = 32 f(α) − 35/2 = 103/6 − 7/(3·2^{2α−3}).

## Checks

- scripts/s.py: S\_k from Lemma 1 against the conjecture, ℓ = 3, 5, 7, many (t₁, t₂), k ≤ 5, α ≤ 3: exact agreement for k ≥ α + 1.
- scripts/q.py: brute-force check of Lemma 1.
- scripts/two.c: brute-force S\_k for ℓ = 2, k ≤ 6 (agrees: α = 1 gives 15; α = 3, 4, 5 give the conjectured values).
- scripts/two\_proof.py: the residue-class sums of the ℓ = 2 proof, exact fractions.
- scripts/q2.py: brute-force table of ρ for ℓ = 2, checking facts (O), (V) and (R).
- scripts/proof\_check.py: symbolic algebra of Steps 4–5.
- scripts/pair\_sums.py: the closed form of R\_m(w) for ℓ = 2 (m ≤ 12), and S\_k for ℓ = 2 at k = α + 1, α + 2, α + 3.
- scripts/class\_sums\_mod8.py: the four finite sums mod 8 used for ℓ = 2 (2048, 1920, 88 and 84, 960).

## Earlier claims

None found (2 Jan 2027): GitHub issue, code and README searches (the arXiv id, the surnames Akbary and Parks, "Lang–Trotter" with "two elliptic curves", "pair", "fixed traces" and "local factor"), isitsolved/journal, the claimant catalogues we track (KAVentures included) and Z. He's index, OpenAlex title and keyword search (hexagonmath.org included) and the 8 citers of the journal version, and a web search of the conjecture. We could not read the journal text itself. ZachL111/open-conjectures-public has two Lang–Trotter preprints (29 Dec 2026): one on a prescribed *sum* of two traces, which cites Akbary–Parks as the separate-traces case, and one on small sums of two traces, which says the fixed-pair conjecture stays open; neither computes the local factors. Left to Solve's Lang–Trotter items concern a single curve.

## Lean

**Complete.** The folder lean/ is a Lake project (Lean 4.36.0, Mathlib v4.36.0; 28 files in LT/, about 2,650 lines, plus Check.lean). A fresh `lake build` takes about 2 minutes once Mathlib is downloaded. Both headline theorems depend only on the standard axioms (propext, Classical.choice, Quot.sound); no `sorry`, no `native_decide`.

Definitions (LT/Top.lean, LT/Main.lean), as in the paper:
- `mcnt N t u`: the number of 2×2 matrices over ℤ/N with trace t and determinant u;
- `Ssum p K t1 t2`: Σ over units u mod p^K of mcnt(t₁,u)·mcnt(t₂,u) (the paper's eq. (4));
- `alpha p t1 t2` = max(ν\_p(t₁+t₂), ν\_p(t₁−t₂)).

Headlines:
- `LT.akbary_parks_odd_complete` (LT/Gek7.lean): for an odd prime p, p ∤ t₁, p ∤ t₂, t₁ ≠ ±t₂ and K ≥ α + 1, Ssum/p^{5K−5} equals the conjectured value (Part 1).
- `LT.akbary_parks_two` (LT/Two11.lean): for 2 | t₁, 2 | t₂, not both divisible by 4, t₁ ≠ ±t₂ and K ≥ α + 3, Ssum/2^{5K−5} = 15 if α = 1 and 103/6 − 7/(3·2^{2α−3}) otherwise (Part 2).
- `LT.gekeler_all` (LT/Gek7.lean): for odd p, #{(a,b,c) mod p^K : a² + bc = d} = p^{2K}ρ\_K(d) for every K and d, with ρ in the recursive form used in the proof; this is Lemma 1, so the Lean proof cites nothing.

Route: the odd case follows Steps 1–5 (files Basic to Main, then Gek1–Gek7 for Lemma 1: the unit case by counting square roots, the case p ∤ d/p by parity, and d ↦ d/p² by writing non-units as p·y). The case ℓ = 2 (files Two1–Two11) proves facts (O), (V), (R) by counting, then the closed form of R\_m(w) above by induction, then the two headline cases; the finite sums mod 8 are checked by `decide`.

Check.lean prints both statements and their axioms.
