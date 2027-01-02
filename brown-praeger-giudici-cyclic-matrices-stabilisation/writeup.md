# Cyclic matrices in subspace stabilisers: the q⁻ᵈ coefficients stop depending on r

\*\*AI-assisted proof (Claude)\*\*

## The question

S. Brown, C. E. Praeger and M. Giudici, \*Proportions of cyclic matrices in maximal reducible matrix groups and algebras\*, arXiv:1105.4078 (2011), end of §4.4. Let c\_{GL,r}(n) be the proportion of cyclic matrices (characteristic polynomial = minimal polynomial) in the stabiliser GL(V)\_U of an r-dimensional subspace U of V = F\_qⁿ, and c\_{GL,r}(∞) = lim\_{n→∞} c\_{GL,r}(n). The authors prove c\_{GL,r}(∞) = 1 − q⁻² + O(q⁻³). Their equation (37) lists the expansions for r ≤ 7, computed in Mathematica, and they write:

> "we believe that for all d ≥ 0 there exists r\_d such that the coefficient of q^{−d} in the expansion of lim\_{n→∞} c\_{GL,r}(n) as a power series in q^{−1} is the same for all r ≥ r\_d. By Theorem 4.22 this statement is true for d = 0, 1, 2 but remains to be proved for all terms in the expansion."

Their later paper with Glasby (J. Algebra 2014, arXiv:1405.6609, Table 2) repeats the same r ≤ 7 data and only says that the coefficients "depend mildly on the dimension r". It states no proof.

## Result

\*\*Theorem.\*\* Write x = 1/q, and let f run over the monic irreducible polynomials in F\_q[t], with a = x^{deg f} and s = y^{deg f}. Then

  c\_{GL,r}(∞) = [yʳ] L(y),  L(y) = (1 − x) ∏\_{f ≠ t} ( 1/((1 − a)(1 − s a)) − a ).

Moreover L(y) = L(0)·G(y)/(1 − y), where, with D = 1 − a + a²,

  G(y) = (1 − x² y) ∏\_{f ≠ t} ( 1 − s a⁴/D − s² a⁴ (1 − a)/D ) = Σ\_k g\_k(x) y^k.

Here g\_1 = −x² + O(x³), and for k ≥ 2 the power series g\_k(x) vanishes to order exactly 2k − 1 at x = 0, with leading coefficient (−1)^{k−1}. Hence

  c\_{GL,r}(∞) = L(0) · (g\_0 + g\_1 + … + g\_r),

and \*\*the coefficient of q^{−d} in c\_{GL,r}(∞) is the same for all r ≥ ⌈d/2⌉\*\*. This proves the conjecture with r\_d = ⌈d/2⌉. For every odd d ≥ 3 this is the least possible r\_d: the q^{−d} coefficient for r = ⌈d/2⌉ − 1 differs from the stable value by ±1 (for example at d = 3, r = 1 gives −2 and every r ≥ 2 gives −3). For even d the least r\_d can be smaller (at d = 6 the coefficient is already fixed from r = 2). The limit r → ∞ exists coefficientwise and equals L(0)·G(1):

  lim\_r c\_{GL,r}(∞) = 1 − q⁻² − 3q⁻³ + q⁻⁴ + 4q⁻⁵ + 4q⁻⁶ − 6q⁻⁷ − 10q⁻⁸ + 2q⁻⁹ + O(q⁻¹⁰).

The formula reproduces all 14 expansions printed in equations (37) and (38) of the paper (r = 1, …, 7, group and algebra), coefficient by coefficient up to q⁻⁷ (`scripts/series_gl.py`, `scripts/series_algebra.py`).

## Proof

\*\*1. An exact formula for c\_{GL,r}(n).\*\* A cyclic matrix A with characteristic polynomial χ makes V ≅ F\_q[t]/(χ) as an F\_q[t]-module. Its centraliser in GL(V) is the unit group of F\_q[A] ≅ F\_q[t]/(χ), of order Φ(χ) = qⁿ ∏\_{f | χ} (1 − q^{−deg f}). So there are |GL(V)|/Φ(χ) cyclic matrices with characteristic polynomial χ. The A-invariant subspaces are the submodules g(A)V, one for each monic divisor g of χ. So A has exactly d\_r(χ) invariant r-dimensional subspaces, where d\_r(χ) is the number of monic divisors of χ of degree r. GL(V) is transitive on r-subspaces, so all stabilisers have the same number of cyclic elements and |GL(V)\_U| = |GL(V)|/#Gr. Counting pairs (A, U) with A cyclic and U invariant gives

  c\_{GL,r}(n) = Σ\_{χ} d\_r(χ)/Φ(χ),

summed over monic χ of degree n with χ(0) ≠ 0. This was checked against a brute-force count of all cyclic matrices in the stabilisers for q = 2, n = 3, 4 and every r: 7/12, 7/12, 97/168, 13/24, 97/168 (`scripts/brute_force_small.py`, `scripts/exact_formula_small.py`).

\*\*2. Generating function.\*\* Both d\_r (marked by y^{deg}) and 1/Φ are multiplicative over the prime-power factors f^e of χ. With T = (u/q)^{deg f},

  Σ\_{n,r} c\_{GL,r}(n) uⁿ yʳ = ∏\_{f ≠ t} [ 1 + (1/(1 − a)) Σ\_{e ≥ 1} T^e (1 + s + … + s^e) ] = ∏\_{f ≠ t} [ 1 + (1/(1 − a)) (1/((1 − T)(1 − sT)) − 1) ].

\*\*3. The limit n → ∞.\*\* Pull out ∏\_{f≠t} (1 − T)^{−1} = (1 − u/q)/(1 − u) and ∏\_{f≠t} (1 − sT)^{−1} = (1 − yu/q)/(1 − yu). These are the zeta function of F\_q[t] with the factor for t removed. Each remaining factor is 1 + (T + sT − sT²)·a/(1 − a). Since there are fewer than q^d/d irreducibles of degree d, the remaining product converges for |u| < q. So, for each fixed r, the y^r coefficient equals (1 − u/q)/(1 − u) times a function analytic in |u| < q. Therefore c\_{GL,r}(n) converges as n → ∞, geometrically fast, to the value of (1 − u)·(that coefficient) at u = 1. Setting u = 1 gives T = a and the stated L(y).

\*\*4. Factorisation.\*\* A direct computation gives

  1/((1 − a)(1 − sa)) − a = (1/(1 − a) − a) · (1 + s a²(1 − a)/(1 − a + a²))/(1 − sa).

Also ∏\_{f ≠ t} (1 − sa)^{−1} = (1 − xy)/(1 − y), and ∏\_{all f} (1 − s a²) = 1 − q·x²y = 1 − xy (the zeta function of F\_q[t] at xy and at x²y). Multiplying (1 + s a²(1 − a)/D) by (1 − s a²) gives 1 − s a⁴/D − s² a⁴(1 − a)/D, the factor shown in G. (Use (1 − a)/D − 1 = −a²/D for the coefficient of s.) The f = t factor of ∏\_{all f}(1 − s a²) is (1 − x²y). So L(y) = L(0)·G(y)/(1 − y), and [yʳ] L = L(0)(g\_0 + … + g\_r).

\*\*5. Valuations.\*\* Divide each factor of G by (1 − s² a⁴). Since 1 − (1 − a)/D = a²/D, the quotient is 1 + V with

  V = (−s a⁴ + s² a⁶) / (D (1 − s² a⁴)).

Also ∏\_{all f} (1 − s² a⁴) = 1 − q·x⁴y² = 1 − x³y² (the zeta function of F\_q[t] at x⁴y²), and its f = t factor is 1 − x⁴y². So

  G = (1 − x² y)(1 − x³ y²)/(1 − x⁴ y²) · E,  E = ∏\_{f ≠ t} (1 + V).

Expanding V in s and a, every monomial s^j a^k has k ≥ 2j + 2 (both terms of the numerator have k − 2j = 2, and 1/D and 1/(1 − s²a⁴) keep k − 2j ≥ 0). Products of such monomials have k − 2j ≥ 2 as well, so the same holds in log(1 + V). The number of monic irreducibles of degree d is N\_d = (1/d) Σ\_{e | d} μ(d/e) x^{−e}, a Laurent polynomial in x of order ≥ −d, and N\_1 − 1 also has order ≥ −1. So in

  log E = Σ\_{d ≥ 1} (N\_d − [d = 1]) log(1 + V(x^d, y^d)),

a monomial y^K x^i from degree d has K = dj and i ≥ d(2j + 2) − d = 2K + d ≥ 2K + 1. For each K only d ≤ K contribute, so log E is a well-defined double series. The same bound i ≥ 2K + 1 (for K ≥ 1) holds in E = exp(log E).

For the prefactor P(y) = (1 − x² y)(1 − x³ y²)/(1 − x⁴ y²), substitute y = w/x². This gives P = (1 − w)(1 − w²/x)/(1 − w²) = (1 − w²/x)/(1 + w). So [y^1] P = −x², and for k ≥ 2, [y^k] P = (−1)^{k−1} x^{2k−1} + (−1)^k x^{2k}.

Now [y^k] G = Σ\_{k₁ + k₂ = k} [y^{k₁}] P · [y^{k₂}] E. Every term with k₂ ≥ 1 has x-order at least 2k₁ − 1 + 2k₂ + 1 ≥ 2k when k₁ ≥ 2, at least 2 + 2k₂ + 1 when k₁ = 1, and at least 2k + 1 when k₁ = 0. So for k ≥ 2 the lowest term of g\_k is the prefactor's (−1)^{k−1} x^{2k−1}, and g\_1 = −x² + O(x³). The product defining L(0) converges x-adically for the same reason (its log has monomials of order ≥ d from degree d). All these series also converge for |x| < 1 and give the analytic functions of step 3. So the "expansion as a power series in q⁻¹" is exactly this series. `scripts/valuation_check.py` confirms the orders and leading coefficients of g\_1, …, g\_8 in exact arithmetic, from the unfactored product.

\*\*6. Stabilisation.\*\* c\_{GL,r}(∞) − c\_{GL,r'}(∞) = L(0)·Σ\_{r < k ≤ r'} g\_k has x-order ≥ 2r + 1 (≥ 2 for r = 0). This exceeds d once r ≥ ⌈d/2⌉. For odd d = 2k − 1 ≥ 3, c\_{GL,k}(∞) − c\_{GL,k−1}(∞) = L(0) g\_k has order exactly d with leading coefficient ±1 (L(0) = 1 + O(x)), so the q^{−d} coefficient changes between r = k − 1 and r = k. ∎

## The algebra version (the same argument)

For the stabiliser M(V)\_U in the full matrix algebra the same count gives c\_{M,r}(n) = ω\_r ω\_{n−r} Σ\_χ d\_r(χ)/Φ(χ) over all monic χ of degree n, with ω\_m = ∏\_{i ≤ m}(1 − q^{−i}). So

  c\_{M,r}(∞) = ω\_r ω\_∞ [yʳ] ∏\_{all f} ( 1/((1 − a)(1 − sa)) − a ) = ω\_r ω\_∞ L\_M(0) [yʳ] H\_M(y)/(1 − y),

where H\_M = ∏\_{all f} (1 + s a²(1 − a)/(1 − a + a²)). Here the monomials y^K x^i of log H\_M have i ≥ K, and ω\_r changes only in order ≥ r + 1. So the coefficient of q^{−d} in c\_{M,r}(∞) is the same for all r ≥ d. This reproduces equation (38) for r = 1, …, 7.

## Lean

\*\*Status: Not complete.\*\* Lean checks steps 4 to 6 (the formal-series part, from the product formula to stabilisation and sharpness). Steps 1 to 3 are by hand.

Project: `lean/` (Lean 4.36, Mathlib; files `CY/Basic.lean`, `CY/Series.lean`, `CY/Main.lean`, `CY/Extra.lean`, 562 lines). `lake build` succeeds, and `lake env lean Check.lean` prints the axioms; every theorem below depends only on the axioms propext, Classical.choice and Quot.sound. There is no `sorry` and no `native_decide`.

Setting: `S = ℚ⟦x⟧` with x = 1/q, and `R = S⟦y⟧`.
- `Q d` is 1/(1 − y^{2d}x^{4d}) (`Q_mul`).
- `Dinv d` is 1/(1 − x^d + x^{2d}) (`Dinv_mul`).
- `Vp d` is V′(x^d, y^d), where V′ = (−s a³ + s² a⁵)/(D(a)(1 − s²a⁴)), so that the quotient of step 5 is 1 + V = 1 + a·V′.
- `block d β N = 1 + Σ_{n<N} β_n · V′(x^d, y^d)^{n+1}`, for arbitrary coefficients β\_n ∈ ℚ⟦x⟧.
- `Einf β` is the infinite product ∏\_{d ≥ 1} block\_d, defined coefficientwise. `coeff_E_stable` proves that the y^K coefficient of the finite products ∏\_{d ≤ D} block\_d (blocks truncated at N) is the same for all D, N ≥ K.
- `P` is (1 − x²y)(1 − x³y²)/(1 − x⁴y²) (`P_mul`).
- `c L0 E r = L0 · Σ_{k ≤ r} [y^k](P·E)`, which is [y^r] of L(0)·P·E/(1 − y) (`c_eq_coeff`).

Headline, `CY.main_inf` (in `CY/Extra.lean`). For every choice of block coefficients β and every L0 ∈ ℚ⟦x⟧:
- `coeff d (c L0 (Einf β) r') = coeff d (c L0 (Einf β) r)` whenever d ≤ 2r and r ≤ r'. That is, the q⁻ᵈ coefficient is fixed for r ≥ ⌈d/2⌉.
- If L0 has constant term 1, then for every k ≥ 2 the coefficients of x^{2k−1} at r = k and at r = k − 1 differ. `not_stable_before` shows the difference is −(−1)^k.

The same statements for the finite products are `CY.main`. Along the way, Lean also proves:
- the order bounds on g\_k (`g_one_dvd`, `g_form`);
- the coefficients of P (`coeff_P`);
- the rational identity of steps 4 and 5, 1/((1−a)(1−sa)) − a = (1/(1−a) − a)(1 − s²a⁴)(1 + aV′)/((1 − sa)(1 − sa²)) (`factor_identity`);
- that for a natural number M the block with β\_n = binom(M, n+1)·x^{d(n+1)} equals (1 + x^d V′\_d)^M (`block_eq_pow`).

Not covered by Lean:
- Step 1: the count of cyclic matrices by characteristic polynomial, and the formula c\_{GL,r}(n) = Σ\_χ d\_r(χ)/Φ(χ).
- Steps 2 and 3: the generating function and the limit n → ∞.
- The passage from the product over the monic irreducibles of F\_q[t] to the formal series in x = 1/q. This covers:
  - grouping the factors by degree d, so that block\_d = (1 + aV′)^{N\_d}, where N\_d is the number of monic irreducibles of degree d other than t;
  - that its coefficients β\_n = x^{d(n+1)}·binom(N\_d, n+1) are polynomials in 1/q, because N\_d is a polynomial in q of degree d;
  - the zeta-function identities that turn ∏\_{f≠t}(1 − s²a⁴) and the other products into P;
  - convergence, i.e. that this series is the paper's expansion in q⁻¹;
  - that L(0) has constant term 1.

The Lean theorem holds for arbitrary β, so none of these facts is needed in Lean beyond the shape of the blocks.

## Checks

- `scripts/brute_force_small.py` counts cyclic matrices in the stabilisers for q = 2, n ≤ 4. `scripts/exact_formula_small.py` evaluates step 1's formula, and the two agree.
- `scripts/numeric_check.py` evaluates the product L(y) directly at q = 11 and q = 101 and compares it with the series (agreement to about 10⁻⁹ at q = 11, the truncation error of the series).
- `scripts/valuation_check.py` computes g\_1, …, g\_8 to x¹⁵ from the unfactored product and prints the least r from which each coefficient of Σ\_{k ≤ r} g\_k is constant (it equals ⌈d/2⌉ for every d ≤ 15 except d = 1 and d = 6).
- `scripts/stable_coefficients.py` multiplies by L(0) and prints, for each d ≤ 15, the least r from which the q⁻ᵈ coefficient of c\_{GL,r}(∞) itself is constant, with its values for r ≤ 8: 0, 0, 1, 2, 2, 3, 2, 4, 4, 5, 5, 6, 6, 7, 7, 8 for d = 0, …, 15.
- `scripts/series_gl.py` and `scripts/series_algebra.py` compute the expansions to q⁻⁹ for r ≤ 7 in exact rational arithmetic.
- The formula's r = 1 and r = 2 rows agree with the paper's analytic derivations, and its r = 3 to 7 rows agree with the paper's Mathematica values.

## Earlier claims

None found. Searched: our own results (the only Glasby–Praeger entry there is a different question, on permutation orders), the KAVentures/conjectures catalogue, GitHub README, code and issue searches by the surnames Brown, Giudici, Praeger and Glasby with "cyclic", and the READMEs of MathNotSlop and 12fn, GitHub code, issues and READMEs ("1105.4078", "cyclic matrices"), He's index, and the OpenAlex citers of arXiv:1105.4078 (two records, both the 2014 J. Algebra paper by Brown, Giudici, Glasby and Praeger, which was read: it gives bounds independent of r, n, q but no stabilisation statement). Not read: S. Brown's PhD thesis (University of Western Australia), on proportions of cyclic matrices in maximal reducible groups and algebras, of which 1105.4078 is essentially a version, and the unpublished paper [BGP] it cites. The AIRR-SCIENCE entry "Unconditional proof of the Glasby–Praeger Conjecture on the density of uncyclic matrices in M(n, q)" (18 Dec 2026) concerns a different conjecture (Glasby–Praeger, J. Algebra 2009, Conjecture 3) and does not mention subspace stabilisers.
