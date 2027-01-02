# Quenched tour lengths dominate annealed ones in simulated annealing for random TSP (Manthey–van Rhijn Conjecture 5.1)

**AI-assisted proof (Claude)**

## Source

B. Manthey and J. van Rhijn, "Towards a Lower Bound for the Average Case Runtime of Simulated Annealing on TSP", [arXiv:2208.11444](https://arxiv.org/abs/2208.11444) (v1, August 2022; OpenAlex W4293167458). The paper proves Conjecture 5.1 for n = 3 (Lemma 5.2) and gives only numerical evidence for n > 3 (Section 5.2, Figure 1, n = 100 and 500).

## The question

Instances: the complete graph K\_n, with independent edge weights W\_e, uniform on [0, 1]. Let S be the set of Hamiltonian cycles (tours), M = |S|, and J(x | w) the length of tour x. At inverse temperature β > 0:

- the quenched distribution π^q\_β is the law of J(X | W), where W is drawn first and then X is drawn from the Gibbs measure P(X = x | W = w) = e^{−βJ(x|w)} / Σ\_y e^{−βJ(y|w)} (the stationary law of Metropolis at temperature 1/β with any symmetric neighbourhood);
- the annealed distribution has density π^a\_β(j) = e^{−βj} ρ(j) / Z, where ρ is the density of the length of one fixed tour (the Irwin–Hall density, a sum of n uniforms) and Z = ∫ e^{−βj} ρ(j) dj.

**Conjecture 5.1.** For every n ≥ 3, J^q stochastically dominates J^a.

## Result

**Theorem.** Conjecture 5.1 holds for every n ≥ 3 and every β > 0: P(J^q > t) ≥ P(J^a > t) for every real t. More generally, it holds for any finite family S of edge sets that all have the same size, and for independent, identically distributed edge weights with ANY distribution (discrete ones included, such as the weights uniform on {0, 1/N, …, 1} used in the paper's experiments). In that general form, ρ is replaced by the law of the total weight of one solution, tilted by e^{−βj}.

## Proof

Write G(w) = 1 / Σ\_y e^{−βJ(y|w)} and Z = E[e^{−βJ(x|W)}], which is the same for every x ∈ S because every solution has the same number of edges and the weights are i.i.d.

For each x, let ν\_x be the product probability measure on the weights in which each edge of x has law proportional to e^{−βw} μ(dw) (μ is the weight law) and every other edge has law μ. Then E[e^{−βJ(x|W)} F(W)] = Z · E\_{ν\_x}[F] for every bounded F. By definition of the quenched law, for every t,

P(J^q > t) = Σ\_x E[ 1{J(x|W) > t} e^{−βJ(x|W)} G(W) ] = Z Σ\_x E\_{ν\_x}[ 1{J(x|·) > t} · G ].

Both 1{J(x|w) > t} and G(w) are nondecreasing in every coordinate of w: each e^{−βJ(y|w)} is nonincreasing in every weight. ν\_x is a product measure, so Harris' inequality (the n-variable Chebyshev association inequality for product measures) gives

E\_{ν\_x}[ 1{J(x|·) > t} · G ] ≥ ν\_x(J(x|·) > t) · E\_{ν\_x}[G].

Under ν\_x, the length J(x|·) has the annealed law, so ν\_x(J(x|·) > t) = P(J^a > t) for every x. Also Z Σ\_x E\_{ν\_x}[G] = Σ\_x E[e^{−βJ(x|W)} G(W)] = 1. Therefore P(J^q > t) ≥ P(J^a > t) · Z Σ\_x E\_{ν\_x}[G] = P(J^a > t). ∎

For n = 3 there is only one tour, and J^q simply has density ρ; this is the paper's Lemma 5.2.

## Remarks

- **Likelihood-ratio order for log-concave weights.** If the weight law has a log-concave density (for example uniform on [0, 1]), the two laws are even ordered in likelihood ratio. The quenched density is e^{−βj} ρ(j) H(j) with H(j) = Σ\_x E[φ\_x(W\_x) | J(x|W) = j], where φ\_x(w\_x) = E[G(W) | W\_x = w\_x] is nondecreasing in each weight of x. By Efron's monotonicity theorem (B. Efron, Ann. Math. Statist. 36 (1965) 272–279), H is nondecreasing, so the density ratio against the annealed law, Z·H, is nondecreasing.
- The proof does not use the neighbourhood structure or the symmetry of K\_n.
- The paper notes (Section 5.1) that Conjecture 5.1 would give the k = 1 case of its Lemma 3.3. That lemma is already proved in the paper, so this is only a second route to it.

## Lean

Lean: in progress (Harris' inequality for finite products of probability measures on ℝ, then the theorem for a family of equal-size edge sets with i.i.d. uniform weights).

## Earlier claims

Searched: our own results, GitHub issues, code and README searches for the arXiv id and for "Manthey" with "simulated annealing", preprint indexes, alexlegeartis/MathNotSlop, 12fn/open-math-progress, OpenAlex (title search and the 3 citing works; Chen–Mikulincer–Reichman–Wein, arXiv 2312.13554, does not treat it). GitHub code search for "Manthey" with "quenched" and "annealed" finds only unrelated work on other Manthey–van Rhijn conjectures. Nothing found. No journal version was found.
