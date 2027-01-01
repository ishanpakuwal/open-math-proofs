# The first pattern a symmetric tent map loses is σ_n (Archer–Lalonde, Conjecture 1)

**AI-assisted proof (Claude)**

**Status:** complete in Lean (Conjecture 1 and the sharp threshold, from the paper's definitions, standard axioms only). The hand proof below is the same argument.

## The question

Source: K. Archer and S. M. Lalonde, *Allowed patterns of symmetric tent maps via commuter functions*, SIAM J. Appl. Dyn. Syst. 16 (2017); arXiv 1606.01317, Section 5, Conjecture 1.

- T_µ(x) = 2µ·min(x, 1−x) on [0,1], with 1/2 < µ < 1, and T = T_1.
- A pattern π of length n is *realised* by a map f at a point x when x, f(x), …, f^{n−1}(x) are distinct and in the relative order π.
- A pattern is *µ-forbidden* if T realises it and T_µ does not.
- σ_n = (n−1) n 1 2 ⋯ (n−2).

**Conjecture 1.** For every 1/2 < µ < 1, if n is the length of the shortest µ-forbidden pattern, then σ_n is µ-forbidden.

## Result

**Theorem.** Conjecture 1 is true. Moreover, write
- h = h_µ for the paper's increasing commuter (T∘h = h∘T_µ),
- H⁻ = lim_{x↑µ} h(x), and
- c_m = 2^{m−1}/(2^{m−1}+1).

Then for every m ≥ 4:
1. T_µ realises σ_m if and only if H⁻ > c_m;
2. if H⁻ > c_m, then T_µ realises every pattern of length m that T realises.

H⁻ = h(µ) unless the orbit of 1/2 under T_µ is periodic. Numerically, h_µ(µ) crosses c_n exactly at the paper's values µ_{n,a} in Table 1 (n = 4, 5, 6, 8, 12; scripts/h.py). Statement 1 improves the paper's Corollary 4.4, which proves avoidance only for h(µ) < 1 − 1/(2^{m−1}−1).

**Length 3.** All five patterns of length 3 that T realises are realised by every T_µ, so the shortest forbidden length is at least 4.
- T_µ has a fixed point q = 2µ/(1+2µ) and a period-2 point p = 4µ²/(1+4µ²), with q < p < µ and 2µ/(1+4µ²) < 1/2.
- Points x with x, or T_µx, just on either side of p give 132, 213, 231 and 312.
- Small x gives 123.

(Lemma W below is false for m = 3: realising 213 under T needs T²y > 4/5 = c_3.)

**Proof of the conjecture from 1 and 2.** Let n be the shortest µ-forbidden length, so n ≥ 4. If H⁻ > c_n, then by 2 no pattern of length n is forbidden, which is a contradiction. So H⁻ ≤ c_n, and by 1 σ_n is forbidden. ∎

## Tools

**Itineraries.** For a point whose T-orbit avoids 1/2, its itinerary is the word w = w_0 w_1 … with w_k = L if T^k y < 1/2 and R otherwise. The *tent order* on words: compare at the first difference, with L < R when the common prefix has an even number of R's, and reversed when odd.

Standard facts for T:
- Every infinite L/R word is the itinerary of exactly one point.
- For points whose orbits avoid 1/2, numerical order equals tent order of itineraries.

A word ending in R^∞ or in a periodic tail other than L^∞ codes a point whose orbit avoids 1/2: hitting 1/2 forces 1, then 0 forever.

**The level c_m.** c_m has itinerary K = (R L^{m−2})^∞, since its orbit is c_m, 2/(2^{m−1}+1), 4/(2^{m−1}+1), … (period m−1). Write B* = R L^{m−2}. A *block* of w at position t is w_t = R followed by its maximal run of L's; a = the number of L's is its length.

**Lemma 0.** Suppose every block of w at a position t ≥ 1 has length ≤ m−3, except that w may end with B*^∞. Then T^k y ≤ c_m for all k ≥ 1.

*Proof.* A shift starting with L is below K, because K starts with R. A shift starting with a block R L^a R, with a ≤ m−3, differs from K at offset a+1, where it has R and K has L. The common prefix has one R, so the shift is smaller. A shift starting at a block of the terminal B*^∞ equals K. ∎

## Lemma W (the combinatorial core)

**Lemma W.** Every pattern π of length m ≥ 4 that T realises is realised at some point y whose itinerary satisfies the hypothesis of Lemma 0. Hence sup_{k≥1} T^k y ≤ c_m.

*Proof.* Realisation is an open condition, so π is realised at a point whose orbit avoids 1/2. Let w be its itinerary. The pattern is fixed by the comparisons of the suffixes w[i..] and w[j..] for 0 ≤ i < j ≤ m−1. Write s = j − i, so 1 ≤ s ≤ m−1. Each comparison is decided at a finite offset.

If w has no block of length ≥ m−2 at a position ≥ 1, we are done. Otherwise, let p ≥ 1 be the first such position: w_p = R, w_{p+1..p+a} = L with a ≥ m−2, and every block at a position in [1, p) has length ≤ m−3.

**Main case.** Put w′ = w_0 … w_{p−1} B*^∞. Then w′ agrees with w on positions ≤ p+m−2, and w′ satisfies Lemma 0. We check that every comparison is unchanged.

- *(i) i > p.* Then p < i < j ≤ m−1 ≤ p+a, so both suffixes start inside the L-run. In w, suffix j reaches the R that ends the run while suffix i still reads L, so suffix i < suffix j. In w′, the run ends at p+m−1 > j, and the same holds.
- *(ii) i ≤ p, decided at an offset d < p−i.* The letters read are at positions ≤ p−1+s ≤ p+m−2, which are unchanged.
- *(iii) i ≤ p, and the suffixes agree up to offset p−i.* At that offset suffix i reads w_p = R and suffix j reads w_{p+s}.
  - If s ≤ m−2, then w_{p+s} = L in both words, so the comparison is decided the same way.
  - The only remaining case is s = m−1, i = 0, j = m−1 with w_t = w_{t+m−1} for 0 ≤ t ≤ p−1. Call this **case E**.

If case E does not occur, w′ realises π.

**Case E.** Then p ≤ m−1. Indeed, if p−m+1 ≥ 1, periodicity gives w_{p−m+1} = w_p = R and w_{p−m+2..p−1} = L^{m−2}: a block of length ≥ m−2 at position p−m+1 ≥ 1, before p, which is impossible. So one of two things holds.

- **E2a:** p ≤ m−2 and w = L^p R L^a …. (Periodicity maps [0, p−1] into the run.) All m pattern points lie inside L^p R L^a. Each L-suffix is ordered by the length of its leading L-run (longer run means smaller). The R-suffix at p is the largest. The run lengths are p−t for t < p, and p+a+1−t′ for p < t′ ≤ m−1. These are all distinct, except for the pair t = 0, t′ = m−1 when a = m−2. So π is one of:
  - x_{p+1} < … < x_{m−1} < x_0 < … < x_p. This is realised by L^{p−1} R B*^∞, whose run lengths are p−1−t and p+m−1−t′, with x_{p−1} < x_p.
  - x_{p+1} < … < x_{m−2} < x_0 < x_{m−1} < x_1 < … < x_p (only when a = m−2). This is realised by L^p R L^{m−3} R^∞. Run lengths: p−t for t < p, and p+m−2−t′ for p < t′ ≤ m−1. The two ties, (0, m−2) and (1, m−1), are settled at the R that ends the run, where the common prefix has one R. This gives x_{m−2} < x_0 and x_{m−1} < x_1. For p = 1, x_{m−1} = 2/3 lies above every L-point and below x_1.
- **E2b:** p = m−1 and w = R L^{m−2} R L^a …. The L-points satisfy x_1 < … < x_{m−2}, and x_0 and x_{m−1} lie above them. So π is one of:
  - (m−1) 1 2 ⋯ (m−2) m, realised by R L^{m−3} R B*^∞;
  - m 1 2 ⋯ (m−1), realised by R L^{m−1} R^∞.

Each replacement word satisfies Lemma 0: the only long block is at position 0, or the word ends in B*^∞. ∎

## The commuter: statements 1 and 2

Facts from the paper:
- h(x) = ½h(2µx) for x ≤ 1/2, and h(x) = 1 − ½h(2µ(1−x)) for x > 1/2;
- h is strictly increasing, with h(0) = 0 and h(1) = 1;
- T∘h = h∘T_µ (Section 2).

Consequences:
- For x ≤ 1/2, h(x) ≤ ½h(µ) = H/2 < 1/2.
- lim_{x↓1/2} h(x) = 1 − H⁻/2 > 1/2, and lim_{x↑1/2} h(x) = H⁻/2.

**Lemma R (range).** If T^k y < H⁻ for all k ≥ 1, then y = h(x) for some x.

*Proof.* Because h is increasing, [0,1] ∖ h([0,1]) is covered by the closed gaps G_z = [h(z−), h(z+)] ∖ {h(z)}. One-sided limits need not be attained: 1 − H⁻/2 is an example. Let z_j = T_µ^j z.

- While z_j ≠ 1/2, the closure of the gap at z_j lies on one side of 1/2. T is continuous and commutes with h, so T maps the gap at z_j monotonically and affinely, with slope ±2, onto the gap at z_{j+1}.
- If the orbit of z never meets 1/2, the gap length doubles forever, so it is 0.
- If n ≥ 0 is the first index with z_n = 1/2, then T^n maps G_z into [H⁻/2, 1 − H⁻/2] ∖ {H/2}. T maps that set into [H⁻, 1].

So every point outside the range has T^{n+1} y ≥ H⁻ with n+1 ≥ 1, which contradicts the hypothesis. ∎

**Proof of 2.** Take the point y from Lemma W. Then T^k y ≤ c_m < H⁻ for k ≥ 1. By Lemma R, y = h(x). Since h is strictly increasing and T^k y = h(T_µ^k x), x realises π under T_µ.

**Lemma C.** If y realises σ_m under T (m ≥ 4), then T^k y ≥ c_m for some k ≥ 1. If T^k y ≤ c_m for every k ≥ 1, then some orbit point equals y* = 1 − c_m/2 and the next one equals c_m.

*Proof.* This is self-contained and does not use the paper's Props. 4.2 and 4.3. Write x_k = T^k y and M = x_1.

- σ_m says three things: x_1 is the largest of the m points; x_2 is the smallest; and x_2 < x_3 < … < x_{m−1} < x_0 < x_1.
- x_1 ≥ 1/2. Otherwise x_2 = 2x_1 > x_1. So x_2 = 2 − 2M.
- Also x_0 < 2/3, because T(x_0) > x_0.
- For 2 ≤ k ≤ m−2, x_k < 1/2. Otherwise x_k ∈ [1/2, 2/3) and x_{k+1} = 2 − 2x_k > 2/3 > x_0, which contradicts x_{k+1} < x_0.
- Hence x_{m−1} = 2^{m−2}(1 − M).

Cases:
- If x_0 < 1/2, then M = 2x_0. From x_{m−1} < x_0 we get 2^{m−2}(1−M) < M/2, that is, M > c_m.
- If x_0 = 1/2, then M = 1.
- If x_0 > 1/2, then x_0 = 1 − M/2.
  - If M ≥ c_m, we are done, with M = c_m only when x_0 = y*.
  - Otherwise x_0 > y*. The condition x_{m−1} < x_0 gives x_0 < r := 2^{m−2}/(2^{m−1}−1).
  - On (1/2, r], T^{m−1}(z) = g(z) := 2^{m−1}(z − 1/2). Indeed T(z) = 2 − 2z ≥ 1/2, T²(z) = 4(z − 1/2), and the doubling stays below 1/2 up to step m−2, because 2^{m−2}(r − 1/2) < 1/2.
  - g(z) − z = (2^{m−1} − 1)(z − r) < 0, and g(y*) = ℓ := 2^{m−2}/(2^{m−1}+1) < 1/2.
  - Let j ≥ 1 be the first index with g^j(x_0) ≤ y*. Then g^{j−1}(x_0) ∈ (y*, r), so g^j(x_0) > ℓ.
    - If g^j(x_0) ∈ (1/2, y*], the next point 2 − 2g^j(x_0) is ≥ c_m, with equality only at y*.
    - If g^j(x_0) = 1/2, the next point is 1.
    - If g^j(x_0) < 1/2, the next point is 2g^j(x_0) > 2ℓ = c_m. ∎

(Archer–Lalonde's Prop. 4.3 states that σ_n is realised only on (ℓ_n, r_n) ∖ {1/2}. The statement is true, but the printed proof has a small slip: 2^{n−3}/(2^{n−2}−1) is slightly larger than (2^{n−2}+1)/2^{n−1}, not smaller. On the leftover piece, T^{n−1} falls linearly from 1 to 2 − 2r_{n−1} ≥ 2/3, so it stays above x. The argument above does not need the proposition.)

**Proof of 1.**
- (⇐) R B*^∞ realises σ_m with T^k y ≤ c_m (this is y*). Apply Lemma R with c_m < H⁻.
- (⇒) Suppose T_µ realises σ_m at x. Moving x slightly (an open condition), its T_µ-orbit avoids 1/2, so T_µ^k x < µ for all k ≥ 1. Then y = h(x) realises σ_m, and T^k y = h(T_µ^k x) < H⁻, strictly, because h is strictly increasing. By Lemma C, some T^k y with k ≥ 1 is ≥ c_m. Hence c_m < H⁻. ∎

## Computer checks (scripts/)

- b.py: for m = 4–7, every pattern that T realises (12, 31, 75, 178 patterns) has a realisation satisfying Lemma 0. The search enumerated prefixes and tails.
- surg.py: runs the surgery of Lemma W on 4,000 random (partly near-critical) exact rational points for each m = 4–9. The pattern was preserved and sup ≤ c_m held exactly in every case. The cases seen were the main case, E2a both kinds, and E2b both kinds.
- h.py: h_µ(µ) jumps across c_n at µ_{n,a} from Table 1.

## Lean

The folder lean/ is a Lake project (Lean 4.36.0, Mathlib v4.36.0; 12 files, about 2,560 lines). To build, run `lake exe cache get` and `lake build` in `lean/`; `lake env lean Check.lean` prints the axioms: only propext, Classical.choice and Quot.sound. No sorry, no native_decide.

Definitions (TM/Mu.lean, TM/Pat.lean), taken from the paper and stated with no cited propositions:
- `Tmu mu x = 2µ·min(x, 1−x)`, and `T = T_1`;
- `PatOK f x m π`: for all i, j < m, f^i(x) < f^j(x) iff π(i) < π(j); `IsPat m π`: π is injective on [0, m); `Allowed f m π`: some x in [0,1] has `PatOK`;
- `MuForbidden µ m π`: π is a pattern that T realises and T_µ does not;
- `sigma m` = (m−1) m 1 2 ⋯ (m−2);
- `IsCommuter µ H`: H is bounded on [0,1] and satisfies the paper's equations H(x) = H(2µx)/2 for x ≤ 1/2 and H(x) = 1 − H(2µ(1−x))/2 for x > 1/2.

Headline theorems (TM/Pat.lean), for 1/2 < µ < 1:
- `archer_lalonde_conjecture_1`: for every n, if some pattern of length n is µ-forbidden, then σ_n is µ-forbidden. `archer_lalonde_conjecture_1_shortest` is the paper's wording (n the shortest µ-forbidden length).
- `sharp_threshold` (m ≥ 4): for any commuter H, T_µ realises σ_m iff c_m < sup{H(x) : 0 ≤ x < µ}. Since H is increasing, this supremum is H⁻.
- `all_allowed_of_sigma` (m ≥ 4): if T_µ realises σ_m, it realises every pattern of length m that T realises.
- `short_allowed`: every pattern of length at most 3 that T realises is realised by T_µ. Lean uses explicit points near the fixed point 2µ/(1+2µ) rather than the period-2 point used above.

How the Lean proof is organised:
- Words and Lemma W: TM/Basic, W, Main, Exc, Exc2, LemmaW.
- Lemma C: TM/LemmaC.
- The binary coding P, with T(P u) = P(shift u): TM/Code, Code2.
- The comparison map is h = P ∘ (T_µ-itinerary). It is increasing and satisfies h∘T_µ = T∘h (TM/Gap). `commuter_unique` shows that it is the paper's commuter.
- Lemma R is `gap_range`. It uses a point x0 < µ with h(x0) > c_m in place of H⁻, which avoids limits.
- The µ-version of Lemma C is `muLemmaC`. It perturbs the realising point so that its orbit never meets 1/2, using that the preimages of 1/2 are countable.

## Notes

- Conjectures 2 and 3 of the same paper are not treated here.
- The paper's Table 1 says T_µ avoids σ_n iff µ < µ_{n,a}. At µ = µ_{n,a} itself, the critical orbit is periodic and H⁻ < h(µ), so statement 1 decides that case by H⁻.

## Earlier claims

Searched 1 January 2027:
- GitHub issue, README and code searches: the arXiv id, the authors, "tent map" with "forbidden pattern", "ordinal patterns", "skew tent", "commuter", "shortest forbidden pattern";
- OpenAlex: all works citing the journal version (three), and title searches for forbidden or ordinal patterns of tent maps, unimodal maps, β-shifts and signed shifts;
- the public collections of AI-written results we know of, and Z. He's preprint index.

We found no earlier proof. Related work that does not treat the question: Elizalde and Moore's papers on patterns of signed shifts (which count the patterns of the full tent map T, not of T_µ), Z. He's "An exact binary-word formula for tent-map ordinal patterns" (December 2026; again the full tent map), and Y.-Q. Li, "Periodicity in generalized tent maps" (SSRN 5412803, 2025), which treats periodicity only. The journal text was not read; the arXiv version (v2) was.

## Rerunning the checks

In `scripts/`: `python3 b.py m L` (pattern length m, prefix lengths m to m+L−1; e.g. `python3 b.py 5 10`), `python3 surg.py m seed trials` (e.g. `python3 surg.py 6 1 4000`) and `python3 h.py`.
