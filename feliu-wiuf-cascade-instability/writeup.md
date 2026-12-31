# The unique steady state of a one-site phosphorylation cascade can be unstable (two layers, and any number of layers)

**AI-assisted proof (Claude)**

## Source

E. Feliu and C. Wiuf, *Enzyme-sharing as a cause of multi-stationarity in signalling systems*, J. R. Soc. Interface 9 (2012) 1224–1232 (arXiv 1101.5799; OpenAlex W2110679019). Motif (j): two one-site modification cycles in a cascade. The phosphorylated substrate S1 of layer 1 is the kinase of layer 2, and each layer has its own phosphatase (F1, F2). Mass action is used, with one enzyme–substrate intermediate per step:

S0+E ⇌ X1 → S1+E,  S1+F1 ⇌ Y1 → S0+F1,  P0+S1 ⇌ X2 → P1+S1,  P1+F2 ⇌ Y2 → P0+F2.

Result (j) of the paper proves that every stoichiometric class with positive totals has exactly one positive steady state. On stability, the supplementary material (Routh–Hurwitz section) says: "This procedure shows stability for all motifs but Motif (j) in which case some negative terms in the expansion of some of the minors occur. ... we have not been able to show that the minors all are positive. However, by random generation of values, it seems that the steady state is stable, though it remains to be proven." The main text says: "We have not been able to determine this for Motif (j)."

## Result

**Theorem.** For Motif (j) with mass-action kinetics, there are positive rate constants and a stoichiometric class with positive totals such that the unique positive steady state of that class is not Lyapunov stable. The rate constants and totals can be chosen with all values in [10⁻⁶, 10⁴].

Example A ([scripts/tamefull.py](scripts/tamefull.py), output [scripts/tame\_output.txt](scripts/tame_output.txt); found by an optimiser over the steady-state parametrisation after using the freedom to rescale time and concentrations, [scripts/tame.py](scripts/tame.py), [scripts/tame3.py](scripts/tame3.py)):

- rates: a^E\_1 = 201/40000000 (≈ 5.0·10⁻⁶), b^E\_1 = 1/400000, c^E\_1 = 1/2000; a^E\_2 = 5010, b^E\_2 = 1/100, c^E\_2 = 5; a^F\_1 = 201/160000 (≈ 1.26·10⁻³), b^F\_1 = 1/400000, c^F\_1 = 1/2000; a^F\_2 = 500001/100, b^F\_2 = 1/200000, c^F\_2 = 5/2.
- steady state: E = 100, F1 = 2000, F2 = 1/10000, S0 = 1/2, P0 = 1000, S1 = 1/10000, P1 = 1000, X1 = 1/2, X2 = 100, Y1 = 1/2, Y2 = 200.
- totals: Ē = 201/2, F̄1 = 4001/2, F̄2 = 2000001/10000, S̄ = 1015001/10000, P̄ = 2300.

**Every rate constant (from 2.5·10⁻⁶ to 5010) and every total (from 100 to 2300) lies inside the range 10⁻⁶ to 10⁴ in which Feliu, Knudsen, Andersen and Wiuf sampled this cascade and always saw stability** (Bull. Math. Biol. 2012, Remark 2.28; see below). Exact check: all 11 right-hand sides vanish, the characteristic coefficients of the Jacobian on the stoichiometric class are positive, Δ3 > 0 and Δ5 < 0, so (as explained under Example B) the Jacobian has an eigenvalue with positive real part. Numerically the unstable pair is 7.84·10⁻⁶ ± 1.153·10⁻³ i.

**Nonlinear instability, in Lean** (lean-tame/, namespace CascTame). `CascTame.motif_j_not_lyapunov_stable`: there is δ > 0 such that for every ε > 0 some positive initial point x0 in the stoichiometric class of the steady state c, with ‖x0 − c‖ < ε, has this property: every forward solution of the mass-action ODE from x0 (continuous on [0, ∞), differentiable for t > 0) reaches ‖x(t) − c‖ ≥ δ at some time t ≥ 0. `CascTame.motif_j_unstable` gives the linear statement (exact steady state, the five conservation laws, the Jacobian, and a solution of the linearisation in the stoichiometric subspace that does not tend to 0). Standard axioms only; details under Lean.

What is cited and not in Lean: (1) uniqueness of the positive steady state in each class, which is the authors' theorem (Result (j)); (2) existence of solutions for all forward time, which is standard because stoichiometric classes here are compact and the positive orthant is forward invariant. The Lean theorem itself makes no existence claim: it covers every forward solution.

**Remark (Example B, the first example found).** Another exact example uses more extreme scales (a^E\_1 = 10⁻⁹, concentrations up to about 10¹¹), so it lies outside the sampled range. It is kept because its numbers are simpler and it carries the Hopf path below. It is also fully in Lean (lean/, namespace CascData, same two theorems).

## Example B in detail


Example B (all values exact; the ODEs are those printed in the paper's supplement):

| rate | value | rate | value |
|---|---|---|---|
| a^E\_1 | 10⁻⁹ | a^F\_1 | 10⁻⁶ |
| b^E\_1 | 10⁻⁶ | b^F\_1 | 10⁻⁶ |
| c^E\_1 | 10⁻³ | c^F\_1 | 10⁻³ |
| a^E\_2 | 1 | a^F\_2 | 1 |
| b^E\_2 | 1/10 | b^F\_2 | 10⁻⁶ |
| c^E\_2 | 1 | c^F\_2 | 10⁻⁶ |

Steady state: E = 10⁶, S0 = 10³, X1 = Y1 = 10⁶/1001, S1 = 1, F1 = 10⁶, P0 = 10⁵, X2 = 10⁶/11, P1 = 2·10⁶/11, F2 = 1, Y2 = 10¹²/11.
Totals: Ē = F̄1 = 1002·10⁶/1001, F̄2 = (10¹²+11)/11, S̄ = 94002001/1001, P̄ = (10¹²+41·10⁵)/11.

Checks, in exact rational arithmetic ([scripts/full.py](scripts/full.py), output [scripts/full\_output.txt](scripts/full_output.txt)):
1. All 11 right-hand sides vanish at this point.
2. The stoichiometric subspace has dimension 6. On it, the Jacobian M (6×6) has characteristic polynomial with all coefficients positive and Hurwitz determinant Δ3 > 0, but **Δ5 < 0**.
3. A real polynomial with Δ5 ≠ 0 has no two roots summing to 0 (Orlando's formula Δ\_{n−1} = ± a0^{n−1} ∏\_{i<j}(λi+λj)), so M has no purely imaginary eigenvalue and det M ≠ 0. A Hurwitz polynomial has all Δk > 0, so M is not Hurwitz. Hence M has an eigenvalue with positive real part. Numerically, the eigenvalues are −181819.2, −100003.1, −0.0015261 ± 0.00078227 i and **+8.631·10⁻⁶ ± 0.0031954 i**.

So this steady state is unstable too, although it is the only positive steady state in its (compact) class.

**Hopf bifurcations.** In the reduced parameters below (values of Example B), Δ5 > 0 and M is Hurwitz at q = 10⁴, while Δ5 < 0 at q = 10⁵, with everything else fixed ([scripts/hopf.py](scripts/hopf.py)). Every positive value of the 13 reduced parameters is realised by some rate constants and steady state, as shown next. So on that one-parameter path the complex pair crosses the imaginary axis, which gives a Hopf point (purely imaginary pair) for Motif (j). An exact Hopf certificate for a path through Example A, with all values in range, is given in the section on periodic orbits below.

## How it was found (proof of the general picture)

Eliminate E, F1, F2, S0, P0 with the conservation laws and keep (X1, X2, S1, P1, Y1, Y2). Then substitute the totals back, as the paper does. The Jacobian at a positive point depends only on 13 positive quantities:
u = a^E\_1E, W = a^E\_1S0 + b^E\_1, c1 = c^E\_1, p = a^E\_2S1, b2 = b^E\_2, c2 = c^E\_2, q = a^E\_2P0, r = a^F\_1F1, σ = a^F\_1S1 + b^F\_1, g1 = c^F\_1, t = a^F\_2F2, τ = a^F\_2P1 + b^F\_2, g2 = c^F\_2:

```
M = [ -u-W-c1   -u          -u       0     -u        0
       0        -p-b2-c2     q      -p      0       -p
       c1        p+b2+c2   -r-q      p      σ        p
       0         c2          0      -t      0        τ
       0         0           r       0     -σ-g1     0
       0         0           0       t      0      -τ-g2 ]
```

(Variable order X1, X2, S1, P1, Y1, Y2.) The steady-state conditions (c^E\_k X\_k = c^F\_k Y\_k and the complex balances) put no constraint on these 13 numbers. Given any positive values, one can choose a^E\_1, a^F\_1, a^E\_2, a^F\_2, the splits b^E\_1 < W, b^F\_1 < σ, b^F\_2 < τ, and the concentrations so that the point is a positive steady state. This is what Examples A and B do.

All characteristic coefficients are polynomials with positive coefficients. Δ3 has 14,099 terms, all positive. Δ5 has 4,574,382 terms, 258 of them negative ([scripts/hd3.py](scripts/hd3.py)). A linear program ([scripts/vert.py](scripts/vert.py)) shows that some negative monomials lie outside the convex hull of the positive ones (separating weight w = (−0.6, −1, −0.6, 0, −1, 0, 1, 0, −1, −0.6, 1, 1, −1) on (u, W, c1, p, b2, c2, q, r, σ, g1, t, τ, g2), with margin 0.2). So Δ5 < 0 along the scaling parameter\_i = T^{w\_i} for large T. This is why random sampling never sees the instability: it needs q, t, τ large and W, b2, σ, g2 small, with a gap of several orders of magnitude. Example B is a rounded point in that region; Example A is a milder point found by optimisation.

Interpretation: S1 is sequestered by layer 2 (in X2) and released again. This hidden negative feedback (retroactivity) is enough to make the steady state oscillatorily unstable, even though each layer has only one phosphorylation site.

## Cascades with any number of layers n ≥ 2

Feliu, Knudsen, Andersen and Wiuf (Bull. Math. Biol. 2012, arXiv 1008.0431) consider the one-site cascade with n layers: in layer i, S0\_i + K\_i ⇌ X\_i → S1\_i + K\_i and S1\_i + F\_i ⇌ Y\_i → S0\_i + F\_i, with K\_1 = E and K\_i = S1\_{i−1} for i ≥ 2. Motif (j) is n = 2. They prove that every class with positive totals has exactly one positive steady state (their main theorem), and in Remark 2.28 they report that random parameters in [10⁻⁶, 10⁴] for 2 ≤ n ≤ 10 always gave a stable steady state.

**Theorem (by hand, not in Lean).** For every n ≥ 2 there are positive rate constants and totals for which this unique positive steady state has an eigenvalue with positive real part on its stoichiometric class, so it is unstable.

*Proof.* Induction on n; n = 2 is Example A (or B). Suppose the (n−1)-layer cascade has rate constants and totals whose positive steady state c has a reduced Jacobian M (on the stoichiometric class) with det M ≠ 0 and an eigenvalue with positive real part. Add layer n with any positive rate constants a, b, c (kinase S1\_{n−1}) and a\_F, b\_F, c\_F (phosphatase F\_n), phosphatase total F̄\_n > 0, and substrate total η·s̄ with s̄ > 0 and η > 0 small. Keep all totals of the old layers fixed. (The complex X\_n contains S1\_{n−1}, so it enters the old substrate total S̄\_{n−1}.)

Write the layer-n substrate species as η·u with u = (s0, x, s1, y), and F\_n = F̄\_n − η y. In these coordinates the system is

- old layers: the (n−1)-layer equations, except that S1\_{n−1}' gets the extra term η(−a S1\_{n−1} s0 + (b + c) x), and S̄\_{n−1} includes η x;
- layer n: u' = A(S1\_{n−1}, F̄\_n − η y) u, where A(K, F) is the 4×4 matrix of the linear reaction cycle s0 ⇄ x → s1 ⇄ y → s0 with rates aK, b, c, a\_F F, b\_F, c\_F.

Everything is polynomial in η, also at η = 0. At η = 0 the old layers are exactly the (n−1)-layer system, and layer n is linear in u. Eliminate one coordinate of u with 1ᵀu = s̄. Then the reduced Jacobian at η = 0 is block lower triangular, with diagonal blocks M and Â, where Â is A(c\_{S1\_{n−1}}, F̄\_n) restricted to {1ᵀu = 0}.

A is a Metzler matrix with zero column sums, and its reaction graph is strongly connected. So by Perron–Frobenius, 0 is a simple eigenvalue with left eigenvector 1, all other eigenvalues have negative real part, and the kernel is spanned by a positive vector. Hence Â is nonsingular (indeed Hurwitz). The point (c, u\*) is a steady state at η = 0, where u\* is the positive kernel vector with 1ᵀu\* = s̄.

The Jacobian there has determinant det M · det Â ≠ 0. By the implicit function theorem there is a smooth branch of steady states (c(η), u(η)) for small |η|. These are positive for small η > 0 and have fixed totals. The eigenvalues depend continuously on η, so the eigenvalue with positive real part persists, and the determinant stays nonzero. The change of coordinates x = η u is linear, so for η > 0 the eigenvalues in the original coordinates are the same. By the theorem of Feliu et al., this branch is the unique positive steady state of its class. By the linearisation theorem it is unstable. This completes the induction. ∎

The proof needs only that the new block is nonsingular. Here it is even Hurwitz, so the added layers bring no new instability; they carry the unstable pair downstream.

**Numerical illustration (60-digit Newton, not exact).** Take Example A for layers 1 and 2. Give every added layer all six rate constants equal to 1, F̄\_i = 1 and S̄\_i = 1, so every value lies in [10⁻⁶, 10⁴]. The positive steady state then has the unstable pair 7.8423·10⁻⁶ ± 1.15321·10⁻³ i for n = 3, 6 and 10 (residuals about 10⁻⁵⁷; [scripts/nl.py](scripts/nl.py), [scripts/nl2.py](scripts/nl2.py)). The same holds with substrate totals 10⁻³ for n = 3, 4, 5 and with S̄\_3 = 100. So unstable examples within the sampled range exist at least for n ≤ 10, the range of Remark 2.28. In these examples the pair hardly moves, because layer 2's active form (P1 = 1000 in Example A) is far more abundant than the next layer's substrate.

## Periodic orbits: a Hopf bifurcation with all values in range

**Theorem (exact certificate plus the Hopf theorem; not in Lean).** Motif (j) has periodic orbits in a stoichiometric class with exactly one positive steady state (boundary steady states are not considered). More precisely: keep all concentrations of Example A fixed, and for μ > 0 set b^E\_1 = μ/400000 and a^E\_1 = (b^E\_1 + c^E\_1)X1/(E·S0), with every other rate constant as in Example A. Then c stays a positive steady state, the totals stay fixed, and μ = 1 is Example A. There is exactly one μ0 > 0 (μ0 ≈ 115.51197257370052, between 1155119/10000 and 1155120/10000) at which a simple Hopf bifurcation occurs. So there is a family of nonconstant periodic orbits near c, with parameter values near μ0 and periods near 2π/ω0, ω0 ≈ 1.16168·10⁻³.

*Certificate* ([scripts/hopf/liu.py](scripts/hopf/liu.py) and [scripts/hopf/cert.py](scripts/hopf/cert.py), exact rational arithmetic in μ):
- The reduced Jacobian M(μ) on the class has entries linear in μ.
- All characteristic coefficients a1, ..., a6 and the Hurwitz determinants Δ1, ..., Δ4 are polynomials in μ with nonnegative coefficients and are not zero, so they are positive for all μ > 0.
- The numerator of Δ5 has degree 5. Its coefficient signs are + + + + − −, so by Descartes' rule it has exactly one positive root μ0. It is squarefree (gcd with its derivative is 1), so dΔ5/dμ ≠ 0 at μ0. Its sign changes from − to + across the interval above.
- By Liu's criterion (W.-M. Liu, J. Math. Anal. Appl. 182 (1994) 250–256: a\_n > 0, Δ1, ..., Δ\_{n−2} > 0, Δ\_{n−1} = 0 and dΔ\_{n−1}/dμ ≠ 0), M(μ0) has one pair of purely imaginary eigenvalues ±iω0 that crosses the imaginary axis with nonzero speed. The other four eigenvalues have negative real part.
- The Hopf theorem (E. Hopf 1942; in the form of Marsden–McCracken, Thm 3.1, or Crandall–Rabinowitz 1977) needs no condition on the first Lyapunov coefficient. It gives a one-parameter family of nonconstant periodic orbits that shrink to c as the family parameter tends to 0, with μ → μ0.
- The orbits lie in the positive orthant (near c) and in the fixed class. By Result (j), c is the only positive steady state of that class for every μ.
- At μ0 all rate constants lie in [2.5·10⁻⁶, 5010]: for example b^E\_1 ≈ 2.89·10⁻⁴ and a^E\_1 ≈ 7.9·10⁻⁶.

**Supercritical, numerically.** The first Lyapunov coefficient at μ0, computed with Kuznetsov's formula for the quadratic reduced field ([scripts/hopf/l1.py](scripts/hopf/l1.py)), is l1 ≈ −4.3349·10⁻⁹, with ⟨p, q⟩ = 1 and |q| = 1. This value is the same at 30, 50 and 80 digits, but it is not interval-certified. If l1 < 0, which we have not certified, the bifurcation is supercritical. Then for μ slightly below μ0 (the unstable side, which contains Example A at μ = 1) there is an orbitally asymptotically stable limit cycle around the unstable steady state.

**n layers.** The Hopf point persists when layers are added as in the previous section. At η = 0 the new block is Hurwitz, so the four conditions (one simple imaginary pair, transversal crossing, all other eigenvalues in the open left half-plane) are open conditions, and the implicit function theorem moves μ0 continuously in η. (By hand; not computed for n ≥ 3.)

**Bearing on the literature.** Sepulchre, Merajver and Ventura (PLoS ONE 7 (2012) e40806, Methods, "Steady States") cite earlier work as finding that sustained oscillations "can arise in signaling cascades only with the concomitant occurence of bistability in the signaling modules". They add that this had been seen only with double-phosphorylation modules, and they assume, without a linear stability analysis, that their single-phosphorylation cascades (which include a two-cycle cascade) have a stable equilibrium. In Motif (j), every module is a single-phosphorylation cycle, and neither the full system (Result (j)) nor any single cycle has more than one positive steady state per class. So the periodic orbits above occur without bistability in any sense of the word, and Example A contradicts the assumed stability. Their sentence reports earlier findings, not a theorem, so this is a counterexample to the reported pattern, not to a proved statement.

## The same question elsewhere in the literature

- Feliu, Knudsen, Andersen, Wiuf, Bull. Math. Biol. 2012 (arXiv 1008.0431), Remark 2.28, on the n-layer one-site cascade with its own phosphatase in each layer (n = 2 is Motif (j)): "For 2 ≤ n ≤ 10, we randomly generated parameters ranging from 10⁻⁶ to 10⁴." In all cases the steady state was stable, "However, we have been unable to provide a mathematical proof." (Example A lies inside that range; Example B, with a^E\_1 = 10⁻⁹, does not.)
- Hell and Rendall, Math. Biosci. 2016 (arXiv 1509.02667), Section 6: for the two-layer cascade of single phosphorylation loops (their diagram (74)) they prove stability only in the Michaelis–Menten limit. They add: "It is not clear that stability might not be lost for general values of the parameters in the MM-MA system." The examples answer this for the mass-action system with intermediates.
- Ventura, Sepulchre and Merajver, PLoS Comput Biol 2008: their statement concerns a reduced model (their equations 6–7, phosphatase much smaller than substrate). There the eigenvalue real parts "are always negative ... and therefore we cannot obtain sustained oscillations in this chain." The examples are in the full mass-action model, so they do not contradict them.
- Sepulchre, Merajver and Ventura (PLoS ONE 2012): see the previous section.

## Lean

Example A (the lead example): [lean-tame/](lean-tame/) (namespace CascTame; `CascTame.motif_j_unstable` and `CascTame.motif_j_not_lyapunov_stable`; 738 lines; concatenated sha256 prefix 68bd58dca944; standard axioms propext, Classical.choice, Quot.sound; no sorry, native\_decide or bv\_decide; build with lean-tame/build.sh). [LinSol.lean](lean-tame/LinSol.lean) adds `CascTame.motif_j_linear_solution_not_tendsto`: a solution of the linearised system, starting in the stoichiometric subspace, exists for all times and does not tend to 0 (via the matrix exponential). The files have the same structure and statements as those for Example B, described below, with Example A's rate constants and steady state. The Lyapunov matrix P is again exact rational (denominators up to 167 digits). Constants that changed in the nonlinear bound: ‖q(e)‖ ≤ 5011‖e‖², ΣΣ|P·L·N| ≤ 4.7·10¹², ΣΣ|P| ≤ 3.4·10¹², smallest steady-state concentration 1/10000. The nonlinear δ is 1/(4·3.61754112·10¹⁹).

Example B: full Lean, standard axioms only (propext, Classical.choice, Quot.sound). No sorry, native\_decide or bv\_decide. Files are in [lean/](lean/) (740 lines; concatenated sha256 prefix 941a0d649a82). Build with lean/build.sh in a Mathlib checkout.

- `CascData.motif_j_unstable` (Main.lean): the 11 mass-action equations `f = N · rate` with the rate constants above. It proves that the point `c` is positive, that `f c = 0`, that the five conservation laws give `W f(x) = 0` for every x, and that `HasFDerivAt f J c` with J the explicit 11×11 Jacobian. It also gives a perturbation `y0 = N w0` in the stoichiometric subspace such that no solution of the linearisation `y' = J y` with `y(0) = y0` tends to 0.
- `CascData.motif_j_not_lyapunov_stable` (NL.lean): nonlinear instability with no linearisation theorem cited. There is δ > 0 (δ = 1/(4·32256·10⁹)) such that for every ε > 0 there is an initial point x0 with these properties: x0 lies in the positive orthant and in the stoichiometric class of c (x0 = c + N w), and ‖x0 − c‖ < ε. Every forward solution of x' = f(x) from x0 (continuous on [0, ∞), differentiable for t > 0) satisfies ‖x(t) − c‖ ≥ δ for some t ≥ 0. So c is not Lyapunov stable.
- Method. In the reduced coordinates z = L(x − c) (six kept species), the conservation laws give x − c = Bz, and z' = Mz + R(z) with M = LJB and R quadratic. An exact rational symmetric P (denominators of about 124 digits) satisfies MᵀP + PM = I, and z0ᵀPz0 > 0 for an explicit z0. Hence V(z) = zᵀPz has V' = |z|² + 2zᵀPR(z) ≥ |z|²/2 near 0 (crude bounds on R through entry sums: ΣΣ|PLN| ≤ 2.1·10¹⁰, ΣΣ|B| ≤ 16). That is the Chetaev argument (Chet.lean); the linear version is Lyap.lean.
- Uniqueness of the positive steady state in its class is the authors' theorem (Result (j)). It is cited, not formalised.
## Checks

- Exact rational arithmetic (sympy) for the steady state, the stoichiometric restriction, the characteristic polynomial and Δ3, Δ5.
- Eigenvalues with 50-digit root finding.
- The reduced 13-parameter Jacobian was rederived from the paper's ODEs ([scripts/red.py](scripts/red.py), [scripts/hd2.py](scripts/hd2.py)).
- 20,000 random high-precision samples (log-uniform over e^{±8}) were all stable. This agrees with the paper's remark and shows that the unstable region is thin.

## Prior art

Searched before reporting:
- OpenAlex: the 81 citers of W2110679019, read by title. Among them: Joshi–Nguyen 2611.02523 (substrate hypergraph cycles; Motif (j) is not of that type, since S1 is an enzyme); Kaneko, Zenodo 24453095 and its Lean 25754836 (determinant sign under loading bounds only; no Hopf); Park, Zenodo 25202566, 25202608, 25198241 (substrate cycles); Conradi–Shiu 2018 review.
- Al-Radhawi–Angeli–Sontag (PLoS CB 2020) prove global stability for the multisite chain "PTM with distinct enzymes". In that chain the modified substrate is never an enzyme, so it is a different network.
- Rendall's MAPK review (1508.07822) does not settle all-single-site cascades.
- Ventura et al. 2008 report only damped oscillations; Hadač et al. 2017 have a minimal oscillator with a double-site second layer.
- GitHub issues, code and README searches (id 1101.5799, "Feliu" "Wiuf", "enzyme sharing", cascade + Hopf): nothing.
- DataCite searches (cascade + phosphorylation + stability or Hopf; Goldbeter–Koshland; "Feliu" AND "Wiuf"; "enzyme sharing"): nothing on this question.
- Indexes of AI-written preprints and results: nothing.
- This repository: nothing.

## Limits

- Example B uses widely separated scales. Example A fits in [10⁻⁶, 10⁴] but still separates time scales (fast layer-2 binding, slow layer-1 steps). The best ratio Re λ / |λ| seen was about 0.009, so the unstable region is thin.
- Periodic orbits are proved (via the exact Hopf certificate and the Hopf theorem, not in Lean). Their stability rests on the sign of l1, which is computed numerically and not interval-certified.
- The nonlinear Lean theorems have very small δ (about 7.8·10⁻¹⁵ for B and 6.9·10⁻²¹ for A, from crude bounds). It shows non-stability, not oscillation.
