"""Checks for the counterexamples to Elkies' Conjecture B (math/9905194, Section 5).

S(k,n) = { x in Z^k : sum x_i mod 3 in {0,1}  and  sum i*x_i mod (k+1) not in {0,...,k-n-1} }.
1. Exact check over the residue group Z_3 x Z_(k+1) (S is a union of cosets of the kernel of
   x -> (sum x_i mod 3, sum i x_i mod k+1), which is onto), for 2 <= k <= 40, 0 <= n < k:
   every point of S has exactly n unit neighbours in S when n >= 1 (at most n always),
   and the density is 2(n+1)/(3(k+1)).
2. Brute force on the torus (Z/15)^4 for k = 4, n = 3, and on (Z/18)^5 for k=5, n=4
   (period lattices of S), listing points explicitly.
3. The explicit 8/15 set of the summary.
"""
import itertools
from fractions import Fraction

def inS(k, n, a, p):
    return a % 3 in (0, 1) and p % (k + 1) >= k - n

def residue_check(k, n):
    degs = set(); cnt = 0
    for a in range(3):
        for p in range(k + 1):
            if not inS(k, n, a, p):
                continue
            cnt += 1
            d = sum(inS(k, n, a + s, p + s * i) for i in range(1, k + 1) for s in (1, -1))
            degs.add(d)
    return degs, Fraction(cnt, 3 * (k + 1))

for k in range(2, 41):
    for n in range(0, k):
        degs, dens = residue_check(k, n)
        assert max(degs) <= n, (k, n, degs)
        assert dens == Fraction(2 * (n + 1), 3 * (k + 1))
        if n >= 1:
            assert degs == {n}
        assert (dens > Fraction(1, 2)) == (4 * n > 3 * k - 1)
print("residue check passed for 2 <= k <= 40")

def torus(k, n, N):
    def member(x):
        return inS(k, n, sum(x), sum((i + 1) * xi for i, xi in enumerate(x)))
    pts = [x for x in itertools.product(range(N), repeat=k) if member(x)]
    worst = 0
    for x in pts:
        d = 0
        for i in range(k):
            for s in (1, -1):
                y = list(x); y[i] = (y[i] + s) % N
                d += member(tuple(y))
        worst = max(worst, d)
    return worst, Fraction(len(pts), N ** k)

for (k, n, N) in [(4, 3, 15), (5, 4, 18)]:
    assert N % 3 == 0 and N % (k + 1) == 0
    print("torus", k, n, N, torus(k, n, N))

R = {0, 1, 3, 4, 7, 9, 10, 12}; c = (1, 2, 4, 5)
steps = [(s * ci) % 15 for ci in c for s in (1, -1)]
assert all(sum(((r + st) % 15) in R for st in steps) == 3 for r in R)
print("explicit 8/15 set in Z^4: every point has exactly 3 neighbours, density", Fraction(len(R), 15))
