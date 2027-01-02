# Is the rank of {k√2} among the earlier fractional parts ever 7? (O'Bryant, WCNT 2002)

**AI-assisted proof (Claude)**

## The question

Kevin O'Bryant, Western Number Theory Conference 2002, Problem 002:07. For irrational α put

  B\_α(k) = #{ 1 ≤ j < k : {jα} < {kα} },

the number of earlier fractional parts lying below {kα}, and let A\_α be the set of values of B\_α. The problem records three computational observations: B\_√2(k) is never 7, B\_−φ(k) is never 3, and B\_{1/e}(k) is never 22. The printed solutions show that the third is false (B\_{1/e}(1061455212978359) = 22) and that the second is true (proved by the editor with Simon Byrne). They add that this "says nothing about whether B\_√2(k) is never 7". Cooper (Quasirandom arithmetic permutations, [arXiv:math/0310384](https://arxiv.org/abs/math/0310384), §4) defines B\_α(k) = |{1 ≤ q ≤ k : {qα} ≤ {kα}}|, which is one more than the count above, and lists as his open question 2: "Is 8 ∉ A\_√2? Is 4 ∉ A\_{−(1+√5)/2}?" (quoted from the arXiv text).

## Result

**Theorem.** B\_√2(k) ≠ 7 for every k ≥ 1.

More precisely, A\_√2 = { B\_√2(k) : {k√2} > 3 − 2√2 }, and the values up to 300 that are not in A\_√2 are exactly those listed at the end.

## Proof

Write v = 3 − 2√2 = (√2 − 1)² ≈ 0.172, s(j) = ⌊j√2⌋, and

  f(j) = 3j + 2s(j).

**Self-similarity.** For every j ≥ 1,

  f(j)√2 − (4j + 3s(j)) = (3 − 2√2)(j√2 − s(j)) = v·{j√2},

and the right side lies in (0, v) ⊂ (0, 1). Hence {f(j)√2} = v·{j√2}. The map f is strictly increasing, because s is nondecreasing.

**Every index with a small fractional part is in the image of f.** Let m ≥ 1 with {m√2} < v and put j = 3m − 2s(m). Then j√2 − (3s(m) − 4m) = (3 + 2√2){m√2} = {m√2}/v, which lies in [0, 1). So s(j) = 3s(m) − 4m, and f(j) = 3(3m − 2s(m)) + 2(3s(m) − 4m) = m. Also 2s(m) < 3m, since 2s(m) ≤ 2√2·m, so j ≥ 1.

**B(f(k)) = B(k).** The map f sends the set counted by B(k) into the set counted by B(f(k)): if j < k and {j√2} < {k√2}, then f(j) < f(k) and {f(j)√2} = v{j√2} < v{k√2} = {f(k)√2}. It is injective. It is also onto: if m < f(k) and {m√2} < {f(k)√2} = v{k√2} < v, then m = f(j) for some j ≥ 1 by the previous paragraph. Monotonicity gives j < k, and dividing by v gives {j√2} < {k√2}.

**Reduction.** If {k√2} < v, the previous paragraph gives j with f(j) = k, so j < k and B(j) = B(k). Repeating, every value of B is a value B(k\*) with {k\*√2} ≥ v (equality cannot occur, since v is irrational and {k\*√2} − v ∈ Z[√2] would have to vanish). Therefore A\_√2 = { B(k) : {k√2} > v }.

**Finite check.** If {k√2} > v, then every j < k with {j√2} < v is counted in B(k). There are already 8 such j below 47, namely j = 5, 10, 17, 22, 29, 34, 39, 46. So B(k) ≥ 8 whenever k ≥ 47 and {k√2} > v. The indices k < 47 with {k√2} > v take the values

  0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 22, 23, 26, 28, 33, 34, 40,

which do not include 7. `scripts/check.py` does this in exact integer arithmetic: it compares {a√2} < {b√2} through (a − b)√2 < s(a) − s(b), squaring with signs. It also checks B(3k + 2s(k)) = B(k) for k < 150. ∎

## Lean

`lean/RK/Main.lean` (235 lines, Lean 4.36.0 with Mathlib) proves

```
theorem RK.obryant_sqrt2 (k : ℕ) (hk : 1 ≤ k) :
    ((Finset.Ico 1 k).filter
      (fun j : ℕ => Int.fract ((j : ℝ) * √2) < Int.fract ((k : ℝ) * √2))).card ≠ 7
```

with the real √2 and `Int.fract` in the statement. It uses only the standard axioms (propext, Classical.choice, Quot.sound) and no `native_decide`. The route is the one above. ⌊j√2⌋ is `Nat.sqrt (2j²)`, a comparison d√2 < e is turned into a sign test on integers, and the cases k < 47 and the eight small j are checked by `decide +kernel`. It compiles in about 10 seconds.

## Remarks

- **General quadratic units (hand argument, not in Lean).** Let α be a real quadratic algebraic integer, α² = sα + t with s, t ∈ Z, and let u = p + qα be a unit of Z[α] with 0 < u < 1 whose conjugate u' is also positive (the square of a fundamental unit will do). For an index j with h = ⌊jα⌋, u(jα − h) = f(j)α − g(j) with f(j) = (p + qs)j − qh and g(j) = ph − qtj integers. Writing z = jα − h and using the conjugate, f(j) = (uz − u'z')/(α − α'), which is positive when u' > 0 (if α > α', then z' = z − j(α − α') < 0; the case α < α' is the same with signs reversed). A short computation gives f(k) − f(j) = u'(k − j) + (u − u')(z\_k − z\_j)/(α − α'), which is positive for k > j because |α − α'| = √(disc) ≥ √5 > 1 > 1 − u/u'. The same holds for the inverse map with u⁻¹, restricted to indices with {mα} < u. So the proof above goes through word for word: B\_α(f(k)) = B\_α(k), and A\_α = { B\_α(k) : {kα} > u }. Since #{j < K : {jα} < u} grows without bound, for any given b one finds K with more than b such j below K, and then b ∈ A\_α is decided by the indices k < K. So **membership of any given number in A\_α is decidable for every real quadratic algebraic integer α**. For a quadratic irrational that is not an algebraic integer, the multiplier ring of Z + Zα still has such a unit, but the monotonicity step needs |α − α'| > 1 − u/u', which can fail, and we have not checked that case. For α = −φ, with u = φ⁻² = (3 − √5)/2, this is the editor's result that 3 is never attained: a run of the reduction gives the missing values 3, 5, 6, 11, 13, 16, 17, 21, 23, 25, 27, 28, 30, 31, 37, 38, 39 up to 40. For 1/e, which is not quadratic, there is no such self-similarity, and the first occurrence of 22 is near k ≈ 10¹⁵.
- The values up to 300 missing from A\_√2 (from `scripts/missing_values.py`; the count of j with {j√2} < v passes 300 at k = 1754): 7, 15, 17, 20, 21, 27, 29, 31, 37, 38, 41, 46, 49, 53, 55, 59, 61, 63, 64, 66, 67, 73, 74, 75, 77, 81, 83, 85, 91, 93, 94, 97, 99, 104, 105, 107, 109, 117, 119, 121, 122, 123, 127, 128, 131, 132, 135, 143, 147, 149, 151, 153, 155, 157, 161, 162, 163, 165, 166, 173, 183, … (108 values up to 300). The proportion of missing values keeps rising slowly: 0.36 up to 300, 0.41 up to 10³, 0.46 up to 10⁴, 0.49 up to 10⁵, 0.50 up to 10⁶ (floating-point run).

## Second and third results: how dense is A\_√2?

This is a hand argument, checked numerically (`scripts/density_check.py`) but not in Lean.

**Theorem 2.** #(A\_√2 ∩ [0, X]) ≤ (½ ln(3 + 2√2)) X + O(√X log X) ≈ 0.8814 X. So the complement of A\_√2 has lower density at least 1 − ½ ln(3 + 2√2) ≈ 0.118, and in particular infinitely many values are never taken.

Write z' for the conjugate of z ∈ Z[√2] (√2 ↦ −√2), z₀ = {k√2} and z₀' = −k√2 − ⌊k√2⌋.

*Rectangle form.* B(k) = #{ w ∈ Z[√2] : 0 < w < z₀, z₀' < w' < 0 }. Indeed, write w = n√2 − h. If 0 < w < z₀ < 1 and w' < 0, then n = (w − w')/(2√2) > 0 and w = {n√2}. The condition z₀' < w' says 2√2(k − n) > z₀ − w, and since 0 < z₀ − w < 1 < 2√2 this holds exactly when n ≤ k − 1. Conversely every 1 ≤ n < k with {n√2} < z₀ gives such a w (with w' = w − 2√2n < 0).

*A pairing.* The map w ↦ −v^m w', for a fixed integer m, preserves Z[√2]. It sends the rectangle (0, z₀) × (z₀', 0) (first coordinate w, second w') onto (0, z₁) × (z₁', 0), where z₁ = −v^m z₀' and z₁' = −v^{−m} z₀. Choose m so that z₁ ∈ (v, 1]; this is possible because −z₀' > 1 and multiplying by v steps down by the factor v. The endpoints cannot occur: z₁' = −v^{−m}z₀ is negative, while the conjugates of v and 1 (namely 3 + 2√2 and 1) are positive. So z₁ ∈ (v, 1). Then z₁ = k₁√2 − h₁ with k₁ = (z₁ − z₁')/(2√2) > 0, so z₁ = {k₁√2}, and the rectangle form gives B(k₁) = B(k). Applying the map twice returns z₀, so k ↦ k₁ is an involution on the primitive indices (those with {k√2} > v). Every value of B is therefore taken by the primitive indices in orbits of size 2, apart from fixed points. The fixed points are the k with z₀ = −v^m z₀'. For each m these z₀ lie on one line through 0 in the plane (w, w'), so they are integer multiples t·g\_m of a smallest one, and |N(g\_m)| ≥ 1 gives g\_m ≥ v^{m/2}. So at most v^{−m/2} of them lie in (v, 1), each with index k > v^{1−m}/(2√2). Summing over m, there are O(√K) fixed points below K. (They begin 1, 2, 3, 6, 9, 12, 15, 20, 25, …, 70, 85, 102, ….)

*Counting primitive indices.* Since √2 has bounded partial quotients, the discrepancy bound |#{1 ≤ j < k : {j√2} < x} − (k − 1)x| ≤ C log(k + 1) holds for all x (Kuipers–Niederreiter, Uniform Distribution of Sequences, Ch. 2, §3). So a primitive k with B(k) ≤ X has v < {k√2} ≤ (X + C log k)/(k − 1), and k ≤ X/v + O(log X). Split these k into blocks of √X consecutive integers, and apply the same discrepancy bound in each block to count the k whose {k√2} lies in the largest such interval for that block. The number of primitive k with B(k) ≤ X is then at most

  ∫₀^{X/v} (min(1, X/t) − v)⁺ dt + O(√X log X) = X ln(1/v) + O(√X log X),

and ln(1/v) = ln(3 + 2√2) ≈ 1.7627. (Numerically the count up to X = 10⁵ is 176,289 = 1.7629 X.)

So the number of distinct values up to X is at most half of (X ln(1/v) + O(√X log X)), plus the O(√X) fixed points. ∎

**Theorem 3 (lower bound).** #(A\_√2 ∩ [0, X]) ≫ X/(log X)^{3/2}.

*Proof.* For a primitive k, put x = {k√2}, h = ⌊k√2⌋ and N = 2k² − h², a positive integer. Then N = x(2√2k − x), so N/(2√2) = kx − x²/(2√2). The discrepancy bound above gives B(k) = (k − 1)x + O(log k). Hence B(k) = N/(2√2) + O(log k). Conversely, let N ≤ T have the form 2a² − b² with a, b ≥ 0. Then z = b + a√2 satisfies z > 0 > z' and −z z' = N. Multiplying by a power of v moves z into (v, 1) without changing this, and gives a primitive index k with 2k² − ⌊k√2⌋² = N and k < (1 + N/v)/(2√2). So k = O(N), and B(k) = N/(2√2) + O(log N). Each value b of B is therefore hit by at most O(log X) of these norms N. By the Landau–Bernays theorem (Selberg–Delange method: the integers represented by the norm form of Z[√2] are those in which every prime ≡ ±3 mod 8 occurs to an even power), there are ≍ T/√log T such N ≤ T. Dividing gives the bound. ∎

Cooper (Corollary 4.29) proves #(A\_α ∩ [n]) ≫ √n / log n for every α with partial quotients bounded in average. For √2 the truth is therefore between X/(log X)^{3/2} and 0.881X. Numerically, the number of distinct norms up to 2√2X, times √log(2√2X)/X, stays near 2.05 for X = 10³ to 3·10⁵. The attained values stay just below the count of distinct norms (0.504X against 0.552X at X = 3·10⁵). So whether A\_√2 has positive density comes down to how widely the error B(k) − N/(2√2) spreads within one norm. Its standard deviation grows like √log k in the data, which is exactly the borderline rate (notes in the folder obryant-sqrt2-range-density-notes).

The same pairing (w ↦ −ε w' with a totally positive unit ε) and count work for any real quadratic algebraic integer α, with ln(1/u) in place of ln(3 + 2√2), so A\_α misses a set of positive lower density whenever ½ ln(1/u) < 1, taking for u the largest totally positive unit below 1. For −φ, u = φ⁻² gives ½ ln(φ²) ≈ 0.481, so more than half of all values are missing in the lower-density sense. This sits beside the MathNotSlop result on Question 3 cited below, which gives a bounded-type α whose range A\_α has density one. Here √2 and −φ, also of bounded type, miss a positive proportion of values, so bounded type alone does not decide the density of the range. For √2 the actual proportion of missing values is near 0.5, so the bound 0.118 is far from sharp. Whether A\_√2 itself has positive density (the other half of Cooper's question) is not settled here. That would need an upper bound on how many primitive indices share one value.

## Earlier claims

- MathNotSlop (GitHub alexlegeartis/MathNotSlop, results/number-theory/continued-fraction-rank-recurrence-density, 26 Dec 2026) answers Questions 2 and 3 of the same problem (rank 1 recurs for every α; a bounded-type α with a density-one range). It states that the original collection settles −φ, and it does not treat √2.
- No other treatment was found: GitHub issue and code searches, the READMEs of 12fn, MathNotSlop, kolinhuang, Toolblox and wray-lee, He's index, the OpenAlex citers of O'Bryant's J. Algebraic Combin. 2004 paper (13, including Bockting-Conrad–Kashina–Petersen–Tenner, "Sós permutations", and Nagata–Takei), the OpenAlex citers of Cooper's J. Number Theory 2005 paper (9, including the 2025 arXiv paper 2512.13027 on ranking tables, which does not treat B\_α), GitHub README and code searches for the surnames O'Bryant and Cooper with topic words, KAVentures/conjectures (whose two Cooper packages treat his power-sum and discrepancy questions, not A\_α), and a web search. Unread: Shutov (2014, Russian, "Farey fractions and permutations generated by {iα}") and Kucheriaviy (2026).
- We could not open the WCNT 2002 problem set itself; the statement above follows a summary of it and Cooper's published version, whose question we checked in the arXiv text.
