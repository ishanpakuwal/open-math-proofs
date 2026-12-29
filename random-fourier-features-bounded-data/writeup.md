# Random Fourier features need far fewer samples on bounded data than conjectured

**AI-assisted proof (Claude)**

**Lean status:** complete (`RFF.few_features`, `RFF.conjecture_false`, `RFF.upper_rate`, `RFF.lower_core`, `RFF.lower_rate`), standard axioms only.

**Source.** Haim Avron, Michael Kapralov, Cameron Musco, Christopher Musco, Ameya Velingker, Amir Zandieh, *Random Fourier Features for Kernel Ridge Regression: Approximation Bounds and Statistical Guarantees*, ICML 2017 (PMLR 70), arXiv 1804.09893.

**Question.** Let K be the Gaussian kernel matrix of n points, λ > 0 and N = n/λ. How many classical random Fourier features are needed so that ZZ\* + λI is a Δ-spectral approximation of K + λI? The paper proves that about N log N always suffice. It also proves that about N are needed for some data when R grows with N (exact conditions under "What stays true" below). For fixed R it says (Section 5): "we conjecture that the upper bound is tight even for bounded domains."

**Answer.** The conjecture is false. For fixed dimension d, radius R, accuracy Δ and failure probability ρ, the number of features needed grows as

exp(Θ(log N / log log N)),

which is smaller than every power N^ε, though larger than every power of log N. Both directions are proved in Lean 4 with Mathlib (`lean/FourierFeatures.lean`, 1,267 lines, only the standard axioms).

**What stays true.** The paper's own lower bound is not affected, because it needs a radius that grows with N. In its notation (n\_λ = N, kernel bandwidth σ = 1/(2π)) there are sets of n evenly spaced points for which s random features fail with probability at least ½ in these cases:

- ICML version, Theorem 8, points in [−R, R]: 3000 (log N)^1.5 ≤ R ≤ √n / (500 √(log N)) and s ≤ N/400.
- arXiv version, Theorem 10, grids in [−R, R]^d: 2000 log N ≤ R ≤ n^{1/d} / (800 √(log N)) and s ≤ N / (13·2^{2d+4}), for d up to about log n / log log n.

Both also restrict n and λ. So for such spread-out data the number of features really is N up to a factor depending on d and a logarithm. Only the extension to bounded domains fails.

## Setting

The kernel is k(x, y) = e^{−|x−y|²/2} on ℝ^d. The frequencies η\_1, …, η\_s are independent N(0, I\_d), and Z has entries e^{−i⟨x\_a, η\_j⟩}/√s. The paper uses e^{−2πi⟨x, η⟩}, which is the same after replacing x by 2πx, so its radius R becomes 2πR here. "Δ-spectral approximation" means (1 − Δ)(K + λI) ⪯ ZZ\* + λI ⪯ (1 + Δ)(K + λI).

**Theorem 1 (few features suffice).** Let |x\_a| ≤ R for all a, and let m ≥ 1 be an integer. If

s ≥ 2^d (N e^{8^m R²})^{2/m} / (ρΔ²),

then ZZ\* + λI is a Δ-spectral approximation of K + λI with probability at least 1 − ρ. So for every ε > 0 a number C·N^ε of features suffices, with C depending only on d, R, Δ, ρ and ε. Taking m of order log log N, exp(C log N / log log N) features suffice.

**Theorem 2 (this rate is right).** For every R > 0 there are c > 0 and N₀ such that for each N ≥ N₀ there are arbitrarily large point sets in [−R, R] for which, with λ = n/N, any s ≤ exp(c log N / log log N) features fail to give a ½-spectral approximation with probability at least ½.

## Proof of Theorem 1

For α ∈ ℂⁿ put f\_α(η) = Σ\_a α\_a e^{i⟨x\_a, η⟩}. Then α\*Kα = E|f\_α(η)|² and α\*ZZ\*α = (1/s) Σ\_j |f\_α(η\_j)|². Write B(α) = α\*Kα + λ|α|².

**1. Energies.** Let b\_a = α\_a e^{−|x\_a|²/2}, and for A > 0 let S\_A = Σ\_{a,c} b̄\_a b\_c e^{A⟨x\_a, x\_c⟩}. Expanding the exponential gives S\_A = Σ\_k A^k q\_k, where q\_k = |Σ\_a b\_a x\_a^{⊗k}|²/k! ≥ 0. Two values are easy: S\_1 = α\*Kα, and S\_A ≤ n|α|² e^{AR²}.

**2. Interpolation.** For t > 0 we have A^k ≤ t + t^{1−m}(A^m)^k: the first term is enough if A^k ≤ t, and the second otherwise. Multiply by q\_k and sum, with A = 8 and t^m = N e^{8^m R²}:

S\_8 ≤ t·α\*Kα + t^{1−m} n|α|² e^{8^m R²} = t·B(α).

**3. Pointwise bound.** Since e^{|x|²/2 + i⟨x, η⟩} = E\_y e^{⟨x, y + iη⟩} for y ∼ N(0, I), f\_α(η) is the average over y of G(y + iη), where G(w) = Σ\_a b\_a e^{⟨x\_a, w⟩}. By Cauchy–Schwarz over the levels k, |G(w)|² ≤ S\_8 e^{|w|²/8}. Averaging over y gives

|f\_α(η)|² ≤ S\_8 e^{|η|²/8} (4/3)^{d/2} ≤ t (4/3)^{d/2} e^{|η|²/8} B(α).

**4. Second moment.** Step 3 bounds the leverage τ(η) = max\_α |f\_α(η)|²/B(α), and therefore E τ(η)² ≤ t²·(4√2/3)^d ≤ 2^d t². In coordinates where B is the sum of squares, the error matrix is an average of s independent centred matrices, and its expected squared Hilbert–Schmidt norm is at most E τ²/s. By Markov's inequality it exceeds Δ² with probability at most 2^d t²/(sΔ²) ≤ ρ. ∎

## Proof of Theorem 2

Take k + 1 equally spaced points of [−R, R], each repeated M times, and let α be the k-th finite difference, α = (−1)^i C(k, i) on the copies of point i. Then |f\_α(η)| = M |2 sin(Rη/k)|^k, which for moderate η is close to M(2R|η|/k)^k.

- The mean of |f\_α|² is driven by |η| near √(2k). It is at least M²(3/2)^k (R²/k)^k for large k.
- With probability at least ½, none of s ≤ e^{k/16}/4 frequencies exceeds √k/2 in size. Then every |f\_α(η\_j)|² is at most M²(R²/k)^k.
- If N ≥ k^{2k}, then λ|α|² ≤ M²(R²/k)^k as well.

So the sampled form is less than half of the true form in the direction α. The largest k with k^{2k} ≤ N is of order log N / log log N. ∎

## What Lean checks

| Name | Statement |
|---|---|
| `RFF.few_features` | Theorem 1, explicit form |
| `RFF.conjecture_false` | C·N^ε features suffice for every ε > 0 |
| `RFF.upper_rate` | exp(C log N / log log N) features suffice |
| `RFF.lower_core`, `RFF.lower_rate` | Theorem 2 |

In the upper statements the *bad* event has probability at most ρ. In the lower ones the bad event has probability at least ½, for data sets of n = M(k + 1) points with k depending on N only and M ≥ 1 arbitrary.

## Numerical check

`scripts/check.py`: 200 equally spaced points in [−1, 1], Δ = ½. It finds the smallest s, up to a factor √2, whose median error over 21 draws is at most ½.

| N | 10³ | 10⁴ | 10⁵ | 10⁶ | 10⁷ | 10⁸ | 10⁹ |
|---|---|---|---|---|---|---|---|
| features | 64 | 512 | 1,448 | 4,096 | 11,585 | 16,384 | 65,536 |

At N = 10⁹ this is about 15,000 times smaller than N. The local growth exponent only falls slowly, as the rate exp(Θ(log N / log log N)) suggests.

## Limits

- The constants depend heavily on R (through e^{R²}-type factors) and on d. There is no conflict with the paper's lower bound, whose radius grows with N.
- The dependence on the failure probability is 1/ρ, from Markov's inequality. A matrix Bernstein argument should give log(1/ρ), but this isn't carried out here.
- Features drawn from the ridge leverage distribution, or from the paper's modified distribution, still do better: they need only a power of log N. So the paper's main message stands: classical sampling is suboptimal, but on bounded data by a much smaller factor than conjectured.
- Only the Gaussian kernel is treated.

## Earlier work

The paper itself is the starting point, and the use of leverage functions is theirs (and Bach's, 2017). No earlier answer to the conjecture, and no bound of the form N^ε or N^{o(1)} for classical Gaussian sampling on bounded data, was found. Searched on 29 December 2026: arXiv (the source has only versions 1 and 2, and version 2 still states the conjecture), the 215 citing papers listed by OpenAlex (all by title, about 45 of the closest and every one from the last six months in full text), later work by the authors (among them Erdélyi–Musco–Musco 2020, arXiv 2006.07340, whose modified features avoid the radius dependence but who give no bound for classical features on bounded data), Li–Ton–Oglic–Sejdinovic (JMLR 2021, arXiv 1806.09178), whose bounds for plain features go through the effective dimension and scale like N, Mahabadi–Silwal–Wagner (arXiv 2610.14751, pointwise guarantees only), GitHub code and issues, Zenodo, and indexes of AI-written preprints and results.
