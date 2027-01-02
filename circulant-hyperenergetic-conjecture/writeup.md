# Circulant graphs G(r, N) with r ≥ 5 are hyperenergetic for every N ≥ 2r + 3

**AI-assisted proof (Claude)**

## Question

D. Blázquez-Sanz and C. A. Marín Arango, *Closed and asymptotic formulas for energy of some circulant graphs*, Linear and Multilinear Algebra (2016), doi:10.1080/03081087.2016.1228806, [arXiv:1602.07730](https://arxiv.org/abs/1602.07730).

For r ≤ ⌊N/2⌋, G(r, N) is the circulant graph on ℤ\_N in which 0 is adjacent to ±1, …, ±r. An n-vertex graph is *hyperenergetic* if its energy (the sum of the absolute values of its adjacency eigenvalues) satisfies E(G) > 2(n − 1) (strict inequality, as in the paper). The paper proves that for each r ≥ 5 only finitely many G(r, N) are non-hyperenergetic, gives G(r, 2r+2) = K\_{2r+2} minus a perfect matching (energy exactly 4r = 2(N−2)) as an example, and ends with:

> "With respect to Theorem [final theorem] (b), we conjecture that the only non-hyperenergetic graph of the form G(r,N) with r ≥ 5 is the graph G(r,2r+2)."

(The bracket stands for the reference to the paper's last theorem, whose part (b) says that for each r ≥ 5 only finitely many G(r,N) are non-hyperenergetic, with G(r,2r+2) as an example.)

**As printed the statement also misses two graphs:** G(r, 2r) = K\_{2r} and G(r, 2r+1) = K\_{2r+1} are complete graphs, whose energy is exactly 2(N − 1), so they are not hyperenergetic either. The content of the conjecture is therefore the case N ≥ 2r + 3, and that is what is proved here.

## Result

**Theorem.** For every r ≥ 5 and every N ≥ 2r + 3, E(G(r, N)) > 2(N − 1). Hence for r ≥ 5 the non-hyperenergetic graphs G(r, N) are exactly G(r, 2r) = K\_{2r}, G(r, 2r+1) = K\_{2r+1} and G(r, 2r+2) = K\_{2r+2} − M.

The proof is **computer-assisted** (exact rational arithmetic for 45 values of r, interval arithmetic for 30 small graphs, and a Lipschitz-certified grid for one two-variable inequality). There is no Lean proof.

## Proof

The eigenvalues of G(r, N) are u(θ\_k), θ\_k = 2πk/N, k = 0, …, N−1, where u(θ) = 2 Σ\_{m=1}^{r} cos mθ.

**Reduction (no aliasing).** Let s(θ) = Σ\_{j=0}^{d} a\_j cos jθ be a real cosine polynomial with |s(θ)| ≤ 1 for all θ. Since |u| ≥ u·s,

  E(G(r,N)) = Σ\_k |u(θ\_k)| ≥ Σ\_k u(θ\_k) s(θ\_k).

The product u·s only has frequencies of size at most r + d. If N > r + d, then Σ\_{k} cos(jθ\_k) = 0 for every 0 < j < N, so the sum equals N times the constant term of u·s, which is Σ\_{m=1}^{r} a\_m. Thus

  **if |s| ≤ 1 and Σ\_{m=1}^{r} a\_m ≥ 2, then E(G(r,N)) ≥ 2N > 2(N−1) for every N ≥ r + d + 1.**

The certificate does not depend on N. It remains to find one s for each r ≥ 5, with d = r + 2 where possible, and to check the finitely many N with 2r + 3 ≤ N ≤ r + d directly.

**1. Large r (r ≥ 50): one explicit family.** With k = 97/100 let

  s\_r(θ) = k [ −0.31 + 0.43 cos θ − 0.20 cos 2θ + 0.19 cos(r−1)θ + 0.15 cos rθ − 0.46 cos(r+1)θ − 0.45 cos(r+2)θ + (1.65/r) Σ\_{m=3}^{r−2} cos mθ ],

of degree d = r + 2. Its coefficient sum is Σ\_{m≤r} a\_m = k(0.57 + 1.65(r−4)/r), which is 2.02536 at r = 50 and increases with r.

To bound |s\_r| for all r at once, put x = rθ and ρ = 1/r = θ/x. Using Σ\_{m=3}^{r−2} cos mθ = [sin((r − 3/2)θ) − sin(5θ/2)] / (2 sin(θ/2)), one gets s\_r(θ) = F(x, ρ) exactly, where

  F(x, ρ) = c₀ + c₁ cos ρx + c₂ cos 2ρx + Σ\_{j=−1}^{2} e\_j cos(x(1 + jρ)) + b q(ρx) cos(x(1+ρ)/2) (1 − 4ρ) sinc(x(1 − 4ρ)/2),

with q(θ) = (θ/2)/sin(θ/2), sinc y = sin y / y and (c₀, c₁, c₂, e₋₁, e₀, e₁, e₂, b) = k(−0.31, 0.43, −0.20, 0.19, 0.15, −0.46, −0.45, 1.65). So the claim "|s\_r| ≤ 1 for every r ≥ 50 and θ ∈ [0, π]" follows from |F| < 1 on {ρ ≤ 1/50, ρx ≤ π}.

- *x ≤ 200.* Explicit bounds |∂F/∂x| ≤ L\_x = 3.218 and |∂F/∂ρ| ≤ L\_ρ(x) (linear in x; they use 1 ≤ q ≤ 1.66, 0 ≤ q′ ≤ 0.6 for θ ≤ 3.3, and |sinc′| ≤ 0.44) turn a grid of 2.2·10⁷ cell centres into a certified bound: max |F| ≤ 0.98939 on the region (scripts/big\_r.py).
- *x ≥ 200 (by hand).* Writing the block sum with e^{i(r−1)θ}/(e^{iθ} − 1) gives
  s\_r(θ) = C(θ) − (b/r) sin(5θ/2)/(2 sin(θ/2)) + Re( e^{irθ} [Z(θ) + (b/r) e^{−iθ}/(e^{iθ} − 1)] ),
  with C(θ) = c₀ + c₁ cos θ + c₂ cos 2θ and Z(θ) = Σ\_j e\_j e^{ijθ}. Since 1/(2 sin(θ/2)) ≤ π/(2θ),
  |s\_r(θ)| ≤ |C(θ)| + |Z(θ)| + bπ/(rθ) = M(θ) + bπ/x.
  A certified one-variable bound gives max M ≤ 0.96993, so |s\_r| ≤ 0.96993 + 1.6005·π/200 ≤ 0.99507 for x ≥ 200.

**2. Small r (5 ≤ r ≤ 49): one exact certificate each.** For each r an LP gives a cosine polynomial; its coefficients are scaled slightly and rounded to rationals (denominators ≤ 10⁹). Writing s as a polynomial P(c) in c = cos θ (Chebyshev expansion), exact Sturm root counting (sympy `count_roots`) shows that 1 − P and 1 + P have no root in [−1, 1], and both are positive at c = 0; so |s| < 1. The exact rational coefficient sums are all ≥ 2 (smallest 2.0041, at r = 8). Degrees: d = r + 2 for 11 ≤ r ≤ 49 and d = 20, 15, 17, 11, 12, 12 for r = 5, …, 10. The certificates are stored in scripts/cert\_*.json.

**3. Leftover graphs.** The certificates cover N ≥ r + d + 1. For r ≥ 11 that is every N ≥ 2r + 3. For r = 5, …, 9 there remain 30 pairs (r, N) with 2r + 3 ≤ N ≤ r + d. Their energies were evaluated in interval arithmetic (mpmath, 40 digits): all satisfy E > 2(N − 1), with smallest certified margin E − 2(N−1) ≥ 1.596 (at r = 5, N = 24) (scripts/leftover.py).

Together these cover every r ≥ 5 and N ≥ 2r + 3. ∎

## Remarks

- The margin is small for r = 5: E(G(5,N))/(2(N−1)) tends to I₅/2 ≈ 1.0435 as N → ∞, where I\_r is the paper's limit constant.
- The method gives E ≥ 2N for all N ≥ r + d + 1, slightly more than hyperenergetic.
- The floating-point evaluation in part 1 adds a safety term of 10⁻¹², far below the certified margin of about 0.005.

## Earlier claims

None found. We searched: OpenAlex citers of the paper (one: a 2021 paper on cubic circulant graphs, which does not treat it), OpenAlex title searches for hyperenergetic circulant graphs, GitHub issues, READMEs and code, Z. He's index, MathNotSlop (one unrelated entry on common-neighbourhood energy), 12fn, Toolbloxindex, kolinhuang0427, KAVentures and web searches.

## Rerunning the checks

Python 3 with numpy, scipy, sympy and mpmath, run from `scripts/`:

- `python3 verify_small.py`: re-checks the 45 stored rational certificates exactly (Sturm counts on [−1, 1], coefficient sums ≥ 2). About half an hour.
- `python3 leftover.py`: interval-arithmetic energies of the 30 leftover graphs.
- `python3 big_r.py`: certified grid for the family s\_r, r ≥ 50 (x ≤ 200), the one-variable bound on M, and the coefficient sum at r = 50. A few seconds.
- `python3 exact_small.py 5 50`: regenerates the certificates from the LP (not needed for checking).
- `energy_scan.py`: plain floating-point energy scan (r ≤ 80), for orientation only.
