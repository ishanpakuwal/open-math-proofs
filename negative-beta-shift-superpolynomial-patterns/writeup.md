# Charlier–Steiner: c_n is not polynomial

**AI-assisted proof (Claude)**

Source: É. Charlier, W. Steiner, *Permutations and negative beta-shifts*, arXiv 1702.00652, IJFCS 29 (2018), doi 10.1142/s0129054118420029. They ask whether c_n = #{π ∈ S_n : B⁻(π) = 1} grows polynomially (printed c_2..c_9 = 2, 5, 12, 19, 34, 57, 82, 115).

Status: c_n grows faster than every polynomial, **complete in Lean** with nothing cited (standard axioms only). By hand, also with nothing cited: log c_n ≥ (log n)²/(2 log 6) − O(log n) and log c_n ≤ C (log n)², so log c_n = Θ((log n)²). The hand proof of Steps 1–4 was line-checked; the Lean route replaces the three quoted facts by the self-contained Steps 2′ and 2″ below.

## Setting (their conventions)

T = T_{−β} : (0,1] → (0,1], T(x) = ⌊βx⌋ + 1 − βx. For 1 < β < 2 the digit is d(x) = ⌊βx⌋ = [x ≥ 1/β], and d_{−β}(x) = d(x) d(Tx) d(T²x)… .
Alternating order on {0,1}^ℕ: at the first difference k, v < w iff v_k < w_k (k odd) or v_k > w_k (k even). Then x < y ⟺ d_{−β}(x) < d_{−β}(y) (their p. 2).

Facts used, all quoted in Charlier–Steiner p. 3:
- (IS) Ito–Sadahiro Thm 10: if a = d_{−β}(1) is not purely periodic of odd minimal period, then w ∈ Ω_{−β} = {d_{−β}(x) : x ∈ (0,1]} iff a ≥ σ^k w > 0a for all k ≥ 0.
- (M) Steiner [11] Thm 3: α < β ⟹ d_{−α}(1) < d_{−β}(1), hence Ω_{−α} ⊆ Ω_{−β}.
- (U) d_{−β}(1) > u for every β > 1, where u = 100111001001… is the fixed point of φ(0) = 1, φ(1) = 100 (Steiner arXiv 1112.1183 eq. (1.5), from Liao–Steiner; Charlier–Steiner use the same u). Checked numerically at β = 2, 1.5, 1.1.
- Pat(x, T, n) = Pat(d_{−β}(x), σ, n) with the alternating order.

## Step 1. The set Y

Y = {w ∈ {0,1}^ℕ : 0u ≤ σ^k w ≤ u for all k ≥ 0}. Y is closed (both order conditions are closed in the product topology).

**Order lemma.** (O1) If x = p x′, y = p y′, then x < y iff x′ < y′ when |p| is even, and x′ > y′ when |p| is odd. (O2) x < y ⟹ φ(x) < φ(y). Proof of O2: after the common prefix p, |φ(p)| ≡ |p| mod 2 since |φ(0)| = 1, |φ(1)| = 3; then φ(0z) = 11… and φ(1z′) = 10…, which first differ at offset 2 (even), so φ(0z) < φ(1z′), same as 0z < 1z′.

**Lemma Y.** For w ∈ Y, a ≥ 0 and c ∈ {0,1}: c^a φ(w) ∈ Y.
The shifts of c^a φ(w) are of four kinds (z, z′ ∈ Y are shifts of w):
1. φ(z): by O2, φ(0u) ≤ φ(z) ≤ φ(u) = u, and φ(0u) = 1u > 0u (first letter). 
2. 0φ(z′) (third letter of a block 100): below u (starts with 0); ≥ 0u iff φ(z′) ≤ u by O1, true by O2.
3. 00φ(z′): below u; ≥ 0u iff 0φ(z′) ≤ u, true (starts with 0).
4. c^b φ(w), 1 ≤ b ≤ a. If c = 1: > 0u (first letter); compared with u = 10…, the second letter is 1 (it is c or the first letter of φ(w)), so it is < u (even position). If c = 0: < u; ≥ 0u iff 0^{b−1}φ(w) ≤ u, true for b = 1 by case 1 and for b ≥ 2 (starts with 0).

0^∞ ∈ Y (0^∞ < u, and 0^∞ ≥ 0u iff 0^∞ ≤ u). So φ^j(0^∞) = (φ^{j−1}(1))^∞ ∈ Y; these tend to u, so u ∈ Y by closedness.

**Aperiodicity.** Every 1 of φ(x) starts a block, and the block is 100 iff that 1 is followed by 00. So from any 1 on, φ(x) is parsed uniquely, and the letter of x is read off each 1. If a tail of φ(x) had period q with period word p, the corresponding tail of x would have period ones(p) < q, provided p contains a 0. For x = u this holds: a run of 1s in φ(x) has length at most 1 + (length of a run of 0s in x), and runs of 0s in u = φ(u) have length at most 2, so u has no 1111. Taking q minimal for u gives a contradiction, so u is not eventually periodic; and if x is not eventually periodic then neither is c^a φ(x). Let Y′ = non-eventually-periodic elements of Y; u ∈ Y′ and Y′ is closed under w ↦ c^a φ(w).

## Step 2. Robust admissibility

(This is the original, line-checked route through three quoted facts. The Lean proof replaces it by Steps 2′ and 2″ below, which use none of them.)


Let w ∈ Y and β > 1. The Yrrap numbers are countable, so pick β₀ ∈ (1, min(β,2)) (so the alphabet is {0,1}) with a₀ = d_{−β₀}(1) not purely periodic of odd period. By (U), a₀ > u, and then 0a₀ < 0u (O1). So a₀ > u ≥ σ^k w ≥ 0u > 0a₀ for all k, and (IS) gives w ∈ Ω_{−β₀} ⊆ Ω_{−β} by (M). Both strict inequalities come from a₀ ≠ u.
If w ∈ Y′, its shifts are pairwise distinct, so π_w = Pat(w, σ, n) is defined for every n and lies in A(T_{−β}) for every β > 1. Hence **B⁻(π_w) = 1**.

## Step 3. A pattern fixes the itinerary

**Lemma.** Fix 1 < β < (1+√5)/2. Let x, y ∈ (0,1] realise the same pattern π ∈ S_n (points x_i = T^i x pairwise distinct, same for y), with digit strings δ, ε. If δ and ε differ on positions 0..n−2, then one of them is ∗1^{n−2} there.
Proof. The digit-1 points are exactly the top ranks, so δ, ε are threshold cuts of the same ranking of x_0..x_{n−1} (equivalently of y_0..y_{n−1}). Restrict attention to positions 0..n−2. Since δ ≠ ε there, the two cuts differ; name the realisations so that x has more 1s among positions 0..n−2. Then every position with ε = 1 has δ = 1, and R = {positions a ≤ n−2 : δ_a = 1, ε_a = 0} is nonempty; fix p ∈ R. Every position a ≤ n−2 with δ_a = 0 has ε_a = 0 and lies below every element of R in the ranking ("below R"). T is decreasing on each branch. Take any position a ≤ n−2 with δ_a = 0. In y, a and p have the same digit and y_a < y_p, so y_{a+1} > y_{p+1}; hence x_{a+1} > x_{p+1}. In x, 1 − βx_a > 2 − βx_p gives x_p − x_a > 1/β, so x_a < 1 − 1/β ("small"). Every other position ≤ n−2 has x ≥ 1/β. Now T(small) > 2 − β, T(z) ≥ 2 − β for every z, and 2 − β > 1 − 1/β because β² − β − 1 < 0. So for 1 ≤ i ≤ n−2, x_i is not small, hence δ_i = 1. ∎
So each pattern has at most one digit string of length n−1 outside {01^{n−2}, 1^{n−1}}.

Apply this at a fixed β₀ < golden ratio with a₀ as in Step 2. For each length-(n−1) prefix v of Y′ choose w ∈ Y′ with prefix v; w = d_{−β₀}(x), and Pat(x) = π_w. Distinct v outside the two exceptions give distinct π_w. So **c_n ≥ P(n−1) − 2**, where P(m) = number of length-m prefixes of Y′.

## Step 4. Counting

Fix m ≥ 1, 0 ≤ a ≤ m−1, k = ⌊(m−a)/3⌋ − 1. For each length-k prefix v of Y′ take w ∈ Y′ extending v; the length-m prefix of 0^a φ(w) is a prefix of Y′. It determines a (first 1 at position a+1) and then v: |φ(v)| ≤ 3k ≤ m − a − 3, so the first k 1s after position a and the two letters after each lie in the prefix. Here k may be 0 or −1; then P(k) = 1 (P(0) = 1 counts the empty word, and we set P(−1) := 1, using only the choice of a). Hence (P nondecreasing)
P(m) ≥ Σ_{a=0}^{m−1} P(⌊(m−a)/3⌋ − 1) ≥ (m/2)·P(⌊m/6⌋ − 1).
Iterating r ≈ log_6 m − 2 times gives log P(m) ≥ Σ_{i<r} (log m − i log 6 − log 4) = (log m)²/(2 log 6) − O(log m). (The floors and the −1 give m_{i+1} ≥ m_i/6 − 2, so m_i ≥ m/6^i − 12/5 ≥ m/(2·6^i) while m/6^i ≥ 5; the loss is at most log 2 per step, absorbed in the O(log m).)
With Step 3: **log c_n ≥ (log n)²/(2 log 6) − O(log n)**, so c_n grows faster than every polynomial. (The data for n ≤ 40 fit log c_n ≈ 0.48 (log n)² + 0.69 log n + 0.76; 1/(2 log 6) ≈ 0.28.)

## Step 2′. Realisation without Ito–Sadahiro or monotonicity

Fix 1 < β < 2 with (U) at β and with T^p(1) ≠ 1 for all p ≥ 1; write a = d_{−β}(1). For a word w put V(w) = Σ_{j≥0} (w_j + 1)(−1)^j / β^{j+1}, so V(cw) = (c + 1 − V(w))/β and V(d_{−β}(x)) = x.
- Comparison: if s < t (alternating order) with first difference at k, and the values of all shifts of s lie in [lo₁, hi₁] and of t in [lo₂, hi₂], then V(t) − V(s) ≥ min(1 − (hi₂ − lo₁), 1 − (hi₁ − lo₂))/β^{k+1}.
- Contraction: if every word of Y has V ∈ [−M, 1 + M], compare s ∈ Y with a (s ≤ u < a; shifts of a have values T^j(1) ∈ (0,1]) and with 0a (0a < 0u ≤ s; V(0a) = 0): this gives V(s) ∈ [−M/β, 1 + M/β]. Starting from |V| ≤ 2/(β−1) and iterating, 0 ≤ V ≤ 1 on Y.
- Strictness: if V(s) = 0 for s ∈ Y then s = 0s′ with V(s′) = 1; following the digits, V(σ^j s′) = T^j(1) and s′_j = a_j for all j (a boundary case would force T^{j+1}(1) = 1). So s′ = a, against s′ ≤ u < a.
- Hence x = V(w) ∈ (0,1] and T^k x = V(σ^k w) with digit w_k: d_{−β}(x) = w.
- Good β: if T^p(1) = 1 with digit word v, then β is a root of the nonzero polynomial (−X)^p + Σ_{j<p}(v_j+1)(−X)^{p−1−j} − 1 (leading coefficient ±1). So the bad β are countable, and good β exist in every interval (1, b).

## Step 2″. Proof of (U): d_{−β}(1) > u for 1 < β < 2

Suppose a = d_{−β}(1) ≤ u. Every expansion then lies in Y: σ^k d(x) = d(T^k x) ≤ a ≤ u since T^k x ≤ 1, and σ^k d(x) ≥ 0a ≥ 0u (by cases on the first digit).
- Desubstitution: for w ∈ Y, after the first 1 the patterns 101 and 1000 are excluded (compare with u = 1001…), so w = 0^∞ or w = 0^b φ(w′), and then w′ ∈ Y (φ is strictly monotone, φ(u) = u, and a shift 0z of w′ below 0u would give φ(z) > u inside w).
- Hence w = 0^b 1^{b′} φ²(w″) with w″ ∈ Y (or one of two degenerate forms). |φ²(v)| ≥ 3|v|, so the number Q(n) of length-n prefixes of Y satisfies Q(n) ≤ (n+1)² Q(⌊n/3⌋+1) + n + 2, and so Q(n) ≤ A·β^{n/2} for all n.
- Points with the same n digits are within β^{−n} of each other (T^n is affine with slope ±β^n there), so T_{−β} has at least ⌊β^n/2⌋ digit strings of length n, all of them prefixes of Y.
- β^n/2 − 1 ≤ A β^{n/2} fails for large n. So a > u. (This is the inequality of Liao–Steiner, here by a counting argument.)

## Upper bound (by hand, not in Lean): log c_n ≤ C (log n)²

No cited facts.

**Renormalisation (the Liao–Steiner renormalisation in elementary form).** Consider maps F on (m,1] with cut c = m + (1−m)/s, left branch F(x) = 1 − s(x−m) on (m,c) (digit 0) and right branch F(x) = 1 − t(x−c) on [c,1] (digit 1); T_{−β} is m = 0, s = t = β. Let J = (c,1] and d = c + (1−c)/t, so F(d) = c. Assume t > 1 (so d < 1), F(1) > m, s(s−1)(t−1) < 1 and s²(t−1) < 1. Then:
- on (c,d), F maps into J with slope −t and digit word 1 = φ(0);
- on (d,1], F(x) < c, F²(x) ≤ F²(1) = m + (1−m)(s−1)(t−1) < c and F³(x) ≥ F³(1) > c, so the first return is F³ with slope −ts² and digit word 100 = φ(1).
The induced map on J is again in the family, with (m, c, s, t) → (c, d, t, ts²). So the F-digits of any point of J whose orbit never lands on d are φ of its digits for the induced map. The point 1 lies right of d, so d_F(1) = φ(d_G(1)). From (β, β) the parameters after r steps are products of powers of β, so for each r there is β_r > 1 such that r steps are valid for 1 < β < β_r. If the orbit of 1 never meets a cut (true for the good β of Step 2′), d_{−β}(1) = φ^r(1…) begins with φ^r(1), a prefix of u of length → ∞. Hence **d_{−β}(1) → u as β ↓ 1 along good β**. Check (scripts/limit_check.py, exact arithmetic): d_{−β}(1) agrees with u on 15, 212, ≥ 1500, ≥ 1500 letters at β = 11/10, 101/100, 1001/1000, 10001/10000, and begins with φ^r(1) for r = 3, 7, ≥ 10, ≥ 10 respectively.

**Openness.** {β : π allowed at β} is open. Take a realising x. If no T^i x (i ≤ n−2) equals 1/β, the finitely many strict inequalities persist for nearby β. If some T^i x = 1/β, then T^{i+1} x = 1. A second hit would make 1 periodic and repeat a point, so there is only one hit. Move x slightly to the side from which T^i x approaches 1/β from the right; the orbit is continuous from that side and all strict inequalities survive. So if B⁻(π) = 1, π is allowed at good β arbitrarily close to 1.

**Counting.**
- Patterns per digit string: on a cylinder of length n the points T^i x are affine in x, so at most n(n−1)/2 crossings occur and at most n(n−1)/2 + 1 patterns come from one digit string. Hence if π is allowed at β, it is one of at most (n²/2 + 1)·N_n(β) patterns, where N_n(β) counts digit strings of length n.
- Let Y_M be the set of w with no shift σ^k w above u, or below 0u, with first difference at an index < M. If d_{−β}(1) agrees with u on its first M letters, every expansion lies in Y_M (because d(1) > u and 0d(1) < 0u differ from u, 0u only from index M on).
- For M ≥ 4 the rules of Step 2″ hold, so Y_M ⊆ {0^∞} ∪ 0^b φ(Y_{⌊M/3⌋−1}): if z > u first at index m, then φ(z) > u first at index ≤ 3m + 2.
- Two such steps give Q_M(n) ≤ (n+1)² Q_{M′}(⌊n/3⌋ + 1) + n + 2 with M′ ≥ M/9 − 2. Each double step divides n by about 3 and M by about 9, so M ≥ C₀ n² keeps M ≥ 4 for all log₃ n steps, and Q_M(n) ≤ n^{C log n}.
- If B⁻(π) = 1, π is allowed at a good β so close to 1 that d_{−β}(1) agrees with u on C₀ n² letters. So c_n ≤ (n²/2 + 1)·n^{C log n}.

With the lower bound: **log c_n = Θ((log n)²)** (both bounds by hand; Lean checks that c_n grows faster than every polynomial). The data for n ≤ 40 fit log c_n ≈ 0.48 (log n)².

## Lean

Lake project in `lean/` (Lean 4.36.0, Mathlib v4.36.0; run `lake exe cache get` and `lake build`, then `lake env lean Check.lean`; 8 files, about 2,090 lines). Standard axioms only (propext, Classical.choice, Quot.sound), no `sorry`.

Headline: `NB.charlier_steiner_complete : ∀ C d : ℕ, ∃ N, ∀ n ≥ N, C * n^d < cn n`, with everything defined from the map:
- `T β x = ⌊βx⌋ + 1 − βx`, digits `itin β x k = [⌊β T^k x⌋ = 1]`;
- `Allowed n β π`: some x ∈ (0,1] has π i < π j ⟺ T^i x < T^j x for all i, j < n;
- `Bminus n π = sInf {β | 1 < β ∧ Allowed n β π}` and `cn n = #{π ∈ S_n : Bminus n π = 1}`.

Also proved: `NB.hypU_holds` (d_{−β}(1) > u for 1 < β < 2). Files: `Sym.lean` (alternating order, φ, block positions), `Y.lean` (Y, u, aperiodicity, prefix count P(m) ≥ c·m^d), `Real.lean` (the map, coding order, Step 3 `lemmaA`, ranks), `Main.lean` (assembly; `cn_superpoly` is the version with (IS), (M), (U) as hypotheses), `Direct.lean` and `Final.lean` (Step 2′), `U.lean` and `U2.lean` (Step 2″).

## Checks

- Exact c_n, n = 2..40 (fast.py, rational arithmetic, β = 1001/1000 and 100001/100000 agree): 2 5 12 19 34 51 72 99 132 172 … The printed values agree for n ≤ 6 and differ for n = 7, 8, 9 (printed 57, 82, 115 in the arXiv version; computed 51, 72, 99). The table in the journal version was not compared.
- c_7 = 51 a second way: witnesses_n7.txt lists, for each of the 51 patterns, an exact rational x whose exact orbit under T_{−1001/1000} realises it. A 128-bit float run found 58; the 7 extra orders are impossible:
  - 5264173, 2563174, 3516427, 1547326, 4351627: for every threshold cut of the ranking into digits, some pair i, j ≤ 5 with the same digit keeps its order at the next step (e.g. 5264173: x0 < x2 but x1 < x3 for every cut except 0010010, where x3 < x0 but x4 < x1), while T reverses order within a branch.
  - 1743652 (only cut 0100100 survives) and 5173264 (only 0010010): the digits force x3 = f(x0), x6 = f(x3) with f affine of slope −β³, so x6 − p = β⁶(x0 − p) at the fixed point p of f. For 1743652, x0 is the smallest point, so x0 < p (else x3 < x0), and then x6 < x0, a contradiction. For 5173264, x3 < x0 forces x3 < p < x0, and then x6 > x0, contradicting x6 < x0.
- For all 100 words v of length 8 and all a, 0^a φ(v) and 1^a φ(v) cut to 16 letters are cylinder words at β = 1.001 (700/700 each).

## Earlier claims

Searched 1 January 2027: GitHub issue, README and code searches (arXiv id, authors, "negative beta-shift", "negative beta" with "patterns"); OpenAlex (the two works citing the journal version, and title searches for negative beta-shifts and transformations, beta-shifts and permutations); DataCite (Zenodo records, deleted ones included); OEIS (neither 2, 5, 12, 19, 34, 51, 72, 99 nor the printed 2, 5, 12, 19, 34, 57, 82, 115 is listed); the public collections of AI-written results we know of and Z. He's preprint index. We found no earlier answer. W. Steiner's habilitation thesis still lists the count of permutations with B⁻(π) = 1 as an open question. The IJFCS journal text could not be read from here.

## Rerunning the checks

In `scripts/`: `python3 fast.py 1001/1000 12` (c_n for n ≤ 12), `python3 why7.py` (the seven float-only orders at n = 7, using `witnesses_n7.txt`), `python3 wit7.py` (rewrites `witnesses_n7.txt`) and `python3 limit_check.py`.
