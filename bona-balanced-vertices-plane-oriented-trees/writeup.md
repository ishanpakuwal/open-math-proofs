# Bóna's expectation on balanced vertices fails for plane-oriented recursive trees

**AI-assisted proof (Claude)**

**Status.** Lean: not complete (proved by hand, with exact checks for 7 ≤ n ≤ 44 and brute force for n ≤ 9).

## The question

M. Bóna, *Balanced vertices in labeled rooted trees*, [arXiv:1705.09688](https://arxiv.org/abs/1705.09688) (v2, 2017). A vertex of a rooted tree is *balanced* if every downward path from it to a leaf has the same length. Let P\_n be the probability that a uniformly random vertex of a uniformly random tree of size n is balanced. Bóna proves that P\_n is weakly decreasing for decreasing binary trees (his Theorem 1.3). In Section 4 ("Further directions") he writes:

> It seems intuitively very likely that in any tree variety, as n goes to infinity, the probability that a vertex chosen uniformly at random from all vertices of all trees of size n is balanced will be monotone decreasing. [...] New ideas are needed for other tree varieties.

## Result

**Theorem.** For plane-oriented recursive trees (increasing plane trees, also called PORTs; the increasing tree variety with degree function φ(y) = 1/(1−y), see Bergeron–Flajolet–Salvy 1992), the sequence P\_n is

1, 1, 1, 9/10, 151/175, 2396/2835, 20399/24255 (n = 1..7), which is decreasing, and then **strictly increasing for every n ≥ 7**,

with limit P\_∞ = 2 Σ\_{m≥1} p\_m/((2m−1)(2m+1)) ≈ 0.88895. So Bóna's expectation (he calls it "intuitively very likely"; it is not stated as a conjecture) fails for this variety: P\_n is eventually increasing, not decreasing. Plane-oriented recursive trees are an increasing tree variety in the sense of Bergeron–Flajolet–Salvy (*Varieties of increasing trees*, CAAP 1992), but they are not one of the three varieties Bóna studies (decreasing binary trees, plane 1-2 trees, non-plane 1-2 trees).

Here p\_m is the probability that the root of a uniformly random PORT of size m is balanced.

## Proof

**Step 1: subtree sizes.** A PORT of size n has 2n−1 insertion gaps (a vertex with d children has d+1). A subtree with s vertices contains 2s−1 of them. The next vertex goes to a uniformly random gap. Let E\_n(m) be the expected number of vertices whose subtree has exactly m vertices. Then

E\_{n+1}(1) = E\_n(1)(1 − 1/(2n−1)) + 1,
E\_{n+1}(m) = E\_n(m)(1 − (2m−1)/(2n−1)) + E\_n(m−1)(2m−3)/(2n−1), m ≥ 2,

and induction gives E\_n(m) = (2n−1)/((2m−1)(2m+1)) for 1 ≤ m < n, and E\_n(n) = 1. (Check, 2 ≤ m < n: (2n−2m)/((2m−1)(2m+1)) + 1/(2m−1) = (2n+1)/((2m−1)(2m+1)).) Conditioned on its size s, the subtree of a vertex is a uniform PORT of size s, because later insertions that land in it pick its gaps uniformly. Whether a vertex is balanced depends only on its subtree, so

n P\_n = Σ\_m E\_n(m) p\_m = (2n−1) S\_n + p\_n, where S\_n = Σ\_{m<n} p\_m/((2m−1)(2m+1)).

**Step 2: the difference.** Using S\_{n+1} = S\_n + p\_n/((2n−1)(2n+1)),

n(n+1)(P\_{n+1} − P\_n) = S\_n − p\_n (2n²−1)/(2n−1) + n p\_{n+1}.    (★)

Since p\_1 = p\_2 = p\_3 = 1, S\_n ≥ 1/3 + 1/15 + 1/35 = 3/7 for n ≥ 4. As n p\_{n+1} ≥ 0 and (2n²−1)/(2n−1) ≤ n+1, it is enough that p\_n (n+1) < 3/7.

**Step 3: p\_n decays exponentially.** Let b\_k(x) be the exponential generating function of PORTs whose root is balanced of rank k, and F(x) = 1 − √(1−2x) that of all PORTs, so p\_n = [x^n]Σ\_k b\_k / [x^n]F. Removing the root gives a sequence of at least one tree, each with root balanced of rank k−1, so

b\_0 = x, b\_k' = b\_{k−1}/(1 − b\_{k−1}) (k ≥ 1).

All coefficients are nonnegative and b\_{k−1} has lowest degree k, so b\_{k−1}(t) ≤ (t/x₀)^k b\_{k−1}(x₀) on [0, x₀]. Hence, with M\_k = b\_k(x₀),

M\_k ≤ x₀ M\_{k−1}/((k+1)(1 − M\_{k−1})) as long as M\_{k−1} < 1.

Take x₀ = 0.7: M\_0 = 0.7, M\_1 = −0.7 − ln 0.3 = 0.50397, then M\_2 ≤ 0.2371, M\_3 ≤ 0.0544, M\_4 ≤ 0.0081, ... (super-exponential decay), so B(0.7) := Σ\_k b\_k(0.7) ≤ 1.51. Then [x^n]Σ b\_k ≤ 1.51·0.7^{−n}. Also [x^n]F = C(2n−2,n−1)/(n 2^{n−1}) ≥ 2^{n−1}/(2n√(n−1)), using C(2j,j) ≥ 4^j/(2√j). So

p\_n (n+1) ≤ 1.51 · 2n√(n−1)(n+1) / (2^{n−1} 0.7^n),

which is 0.341 < 3/7 at n = 35 and decreases for n ≥ 35 (ratio ≤ (1+1/n)^{2.5}/1.4 < 1). By (★), P\_{n+1} > P\_n for all n ≥ 35.

**Step 4: small n.** Exact rational computation (`scripts/port.py`) of p\_n and P\_n for n ≤ 45 gives P\_{n+1} < P\_n for 3 ≤ n ≤ 6 and P\_{n+1} > P\_n for 7 ≤ n ≤ 44. An independent brute-force enumeration of all PORTs with n ≤ 9 (`scripts/brute.py`; 2,027,025 trees at n = 9) gives the same P\_n, e.g. P\_7 = 20399/24255 ≈ 0.84102 < P\_8 = 50527/60060 ≈ 0.84128.

**Limit.** Since p\_n → 0 fast, P\_n → 2 S\_∞ ≈ 0.889. ∎

## Remarks (computed, not proved)

- Same method for random recursive trees (φ = e^y): there E\_n(m) = n/(m(m+1)) for m < n, and one gets (n+1)(P\_{n+1} − P\_n) = p\_{n+1} − p\_n. So there P\_n is decreasing exactly when p\_n is. p\_n is decreasing for n ≤ 22 (`scripts/q.py`), but this is not proved here.
- For Bóna's own two other varieties (plane and non-plane 1-2 trees), P\_n is decreasing for n ≤ 22 (`scripts/q.py`). Bóna's route goes through the root probabilities p\_{n,k} (root balanced of rank k) decreasing in n. For recursive trees they are decreasing for k+1 ≤ n ≤ 30 (`scripts/mono.py`), but his matching argument does not close as it stands. For non-plane 1-2 trees they are not monotone (for example k = 3, n = 6 → 7). For plane 1-2 trees p\_n is *not* monotone (it goes up at n = 6 and n = 10), so Bóna's route through monotone root probabilities does not carry over there. Neither case is settled here.
- Intuition for the counterexample: leaves are always balanced, and in a PORT the expected share of leaves, (2n−1)/(3n), goes up with n. Larger balanced vertices are exponentially rare, so from n = 7 on the growing share of leaves wins.

## Earlier claims

No earlier answer found. Searched: OpenAlex (title and topic searches; the paper's only citer, *The lemniscate tree of a random polynomial*, Ann. Inst. Fourier 2021, is about something else), GitHub issues and README searches for the arXiv id and for "balanced vertices", Z. He's catalogue (index.csv), and the claimant READMEs we track (MathNotSlop, 1337isnot1337, LuminaBench, Toolblox, 12fn, DannyExperiments and others). A journal version of the paper was not found. GitHub code searches (arXiv id; "balanced vertices" "Bona"; isitsolved/journal) found nothing relevant.

## Files

- `scripts/port.py`: exact p\_n, P\_n for PORTs, n ≤ 45.
- `scripts/brute.py`: brute-force enumeration of PORTs, n ≤ 9.
- `scripts/q.py`: general increasing-tree families (binary, 1-2 trees, recursive, PORT, ternary).
- `scripts/tail_bound.py`: constants for Step 3.
