# The determinants of Stockmeyer's non-reconstructible tournaments differ by exactly one

**AI-assisted proof (Claude)**

**Status:** proved by hand, with computer checks. Lean: complete for the theorem (the Hamiltonian-cycle corollary is cited from Pouzet).

## The question

Stockmeyer (1977) built, for every n ≥ 1, two non-isomorphic tournaments B\_n and C\_n on {0, 1, …, 2^n} with the same deck, which refuted the reconstruction conjecture for tournaments. Let A\_n be the tournament on {1, …, N}, N = 2^n, with an arc i → j exactly when odd(j − i) ≡ 1 (mod 4), where odd(x) is the largest odd divisor of x. In B\_n, vertex 0 dominates the even vertices and is dominated by the odd ones. In C\_n it is the other way round.

Pouzet (1979) reports that Dumont checked |det B\_n − det C\_n| = 1 for n ≤ 6 (det means the determinant of the 0/1 adjacency matrix). Bankoussou-mabiala, Boussaïri, Chaïchaâ, Chergui and Lakhlifi ([arXiv:1910.13914](https://arxiv.org/abs/1910.13914); Ann. Comb. 2022, "The Idiosyncratic Polynomial of Digraphs") write: "This fact is perhaps true for arbitrary n but we are not able to prove it". They prove only that the two determinants have different parity (their Proposition 1).

## Result

**Theorem.** det B\_n − det C\_n = 1 for every n ≥ 2, and it is −1 for n = 1.

**Corollary.** By Pouzet's identity for digraphs with the same deck, det G − det H = (−1)^{v+1}(C(G) − C(H)), where v is the number of vertices and C counts Hamiltonian cycles. So B\_n and C\_n have Hamiltonian cycle counts that differ by exactly one. (Pouzet's identity is quoted as Lemma 6 of arXiv 1910.13914. We did not re-derive it.)

Computed: the exact determinants for n ≤ 10 (up to 1025 × 1025 matrices; `scripts/stock.py`) agree with the theorem.

## Proof

Write M = adj(A\_n), and let e and o be the 0/1 indicator vectors of the even and odd vertices in {1, …, N}.

**Step 1 (bordered determinants).** For a square matrix A, det [[0, x^T], [y, A]] = −x^T adj(A) y. B\_n has first row (0, e^T) and first column (0, o), and C\_n has first row (0, o^T) and first column (0, e). So

det B\_n − det C\_n = o^T M e − e^T M o =: D\_n.

**Step 2 (reversal).** Let P be the permutation matrix of i ↦ N + 1 − i. Since odd(−x) = −odd(x), the reversal maps A\_n to its transpose: P A\_n P = A\_n^T. Since N + 1 is odd, P swaps parities: P e = o. So P M P = adj(A\_n^T) = M^T, and

o^T M o = e^T P M P e = e^T M^T e = e^T M e. (∗)

By the matrix determinant lemma, det(A + s u v^T) = det A + s v^T adj(A) u. So o^T M e = det(A\_n + e o^T) − det A\_n and e^T M o = det(A\_n + o e^T) − det A\_n. Using P again, det(A\_n + o e^T) = det(A\_n^T + e o^T). Hence

D\_n = det(A\_n + e o^T) − det(A\_n^T + e o^T). (1)

**Step 3 (block form).** List the odd vertices 2a − 1 first and the even vertices 2a second (a = 1, …, N/2). Inside each class, the arc condition is odd(2(b − a)) = odd(b − a) ≡ 1, so both diagonal blocks are A\_{n−1}. From odd 2a − 1 to even 2b, the difference 2(b − a) + 1 is ≡ 1 (mod 4) exactly when b − a is even. From even 2a to odd 2b − 1, the difference 2(b − a) − 1 is ≡ 1 exactly when b − a is odd. With X = A\_{n−1}, m = N/2, and ε, ω the indicators of even and odd a in {1, …, m}:

A\_n = [[X, P0], [P1, X]], P0 = εε^T + ωω^T (entries [a ≡ b mod 2]), P1 = J − P0.

The vector e o^T adds J to the lower-left block. Writing W = [ε ω] (m × 2), every off-diagonal block has the form W C W^T with C a 2 × 2 matrix:

- A\_n + e o^T = [[X, W I W^T], [W C\_v W^T, X]] with C\_v = [[1, 2], [2, 1]];
- A\_n^T + e o^T = [[X^T, W C\_1 W^T], [W C\_v' W^T, X^T]] with C\_1 = [[0, 1], [1, 0]] and C\_v' = [[2, 1], [1, 2]].

**Step 4 (reduction to a 2 × 2 matrix).** For invertible X, the matrix determinant lemma applied to diag(X, X) + diag(W, W) [[0, C\_u], [C\_v, 0]] diag(W, W)^T gives

det [[X, W C\_u W^T], [W C\_v W^T, X]] = det(X)^2 · det(I\_4 + diag(G, G) [[0, C\_u], [C\_v, 0]]), G = W^T X^{−1} W.

Write K = W^T adj(X) W = det(X) G = [[a, b], [c, f]], with a = ε^T adj(X) ε, b = ε^T adj(X) ω, c = ω^T adj(X) ε, f = ω^T adj(X) ω. For X^T, K becomes K^T. Expanding both 4 × 4 determinants and subtracting (symbolic computation, `scripts/stock3.py`) gives, with every power of det X cancelling,

det(H\_1) − det(H\_2) = −(a − b + c − f)(a + b − c − f) = (c − b)^2 − (a − f)^2, (2)

where H\_1 and H\_2 are the two matrices in Step 3. Both sides of (2) are polynomials in the entries of X, and (2) holds whenever det X ≠ 0, so it holds for every square X. `scripts/stock4.py` checks (2) directly on random integer matrices X of sizes 2, 4 and 6.

**Step 5 (induction).** With X = A\_{n−1}, the vectors ε and ω are the even and odd indicators at level n − 1. So a − f = 0 by (∗), and c − b = D\_{n−1}. By (1) and (2), D\_n = D\_{n−1}^2 for n ≥ 2. For n = 1, A\_1 = [[0, 1], [0, 0]] and adj(A\_1) = [[0, −1], [0, 0]], so D\_1 = M\_{12} − M\_{21} = −1. Hence D\_n = 1 for all n ≥ 2. ∎

## Earlier claims

Searched on 2 Jan 2027, with nothing found that settles the question:

- GitHub issues, code and README search for the arXiv id and for Stockmeyer / determinant / tournament.
- The claim collections, including He's index and the collected claimant READMEs.
- OpenAlex citers: the journal version has one citer, Boussaïri–Chaïchaâ–Chergui–Lakhlifi, arXiv 2105.02715 (LAMA 2021), which does not treat it.
- McKay's census (arXiv 2102.01942), Stockmeyer's Census II (arXiv 2110.06158), and a web search.

Citers of Pouzet's "Note sur le problème de Ulam" (1979; 13 in OpenAlex) and OpenAlex searches for later work on Stockmeyer's tournaments with determinants or Hamiltonian cycles found nothing on it.

One GitHub repository, eliottcassidy2000/math (a results note and audit dated 4 Nov 2026), quotes Dumont's check through arXiv 1910.13914. It concludes that the statement is in the literature for n ≤ 6 only (orders 3 to 65), and it gives no proof for all n. We searched its files again on 2 Jan 2027 and found nothing newer on this.

Not read: the Annals of Combinatorics text (we could not open the Springer page) and Pouzet's 1979 paper.

## Lean

The folder `lean/` is a Lake project (Lean 4.36.0, Mathlib v4.36.0): five files in `ST/`, 383 lines. A fresh build takes about 25 s. The headlines use only the standard axioms (propext, Classical.choice, Quot.sound). There is no sorry and no native\_decide. `Check.lean` prints the axioms.

- `ST.stockmeyer_det_diff (n) (hn : 2 ≤ n) : det (B n) - det (C n) = 1`, over ℤ.
- `ST.stockmeyer_det_diff_one : det (B 1) - det (C 1) = -1`.

Definitions, as in the paper:
- `A n` is indexed by Fin (2^n), where index i is vertex i + 1. It has entry 1 exactly when i ≠ j and odd(j − i) ≡ 1 (mod 4).
- odd(d) = d / 2^k, where 2^k exactly divides d; it is defined by recursion and keeps the sign.
- `B n` and `C n` are indexed by Fin 1 ⊕ Fin (2^n), where inl 0 is vertex 0. The other vertices are joined as A n, and vertex 0 is joined to the even and odd vertices as in the paper.

How the Lean proof goes:
- `ST.core` is identity (2), for every integer matrix X. It is first proved over a field for invertible X (`core_field`), using det\_fromBlocks₁₁, det\_add\_mul and 2 × 2 determinants. It then passes to every matrix through X ↦ charmatrix(−X) over the fraction field of ℚ[t], evaluated at t = 0.
- `det_border` is the bordered determinant, with no invertibility assumption.
- `rev_step` and `Sd_zero` are the reversal steps.
- `blockT` and `blockN` give the block decomposition of A\_{n+1}, through the interleaving bijection `sig`.
- `Dl_two_le` is the induction.
