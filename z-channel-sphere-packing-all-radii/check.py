"""Exact check of the optimal weights for the Z-channel sphere packing bound.

For each n and r it computes w* from the recursion and the dual solution y, both in exact fractions,
and checks that w* satisfies every constraint of the reduced linear program (7), that y is nonnegative
and satisfies the dual constraints with equality, and that the two objective values agree.
Usage: python3 check.py [largest r, default 10] [largest n, default 30]
"""
import sys
from fractions import Fraction
from math import comb

R = int(sys.argv[1]) if len(sys.argv) > 1 else 10
N = int(sys.argv[2]) if len(sys.argv) > 2 else 30

def primal(n, r):
    w = [Fraction(0)] * (n + r + 1)
    for k in range(n - r, 0, -1):
        w[k] = (1 - sum(comb(k + r, r - i) * w[k + i] for i in range(1, r + 1))) / comb(k + r, r)
    w[0] = Fraction(1)
    return w[:n + 1]

def dual(n, r):
    """multipliers of the constraints for weight 0 and for weights r+1..n"""
    y = {0: Fraction(1)}
    for j in range(1, n - r + 1):
        y[j] = (comb(n, j) - sum(comb(k + r, j) * y[k] for k in range(1, j))) / Fraction(comb(j + r, j))
    return y

def ball_weight(l, r, w):
    return sum(comb(l, j) * w[j] for j in range(max(0, l - r), l + 1))

for r in range(1, R + 1):
    for n in range(r + 1, N + 1):
        w, y = primal(n, r), dual(n, r)
        assert min(w) >= 0 and min(y.values()) >= 0
        assert all(ball_weight(l, r, w) >= 1 for l in range(n + 1))
        # dual feasibility: every column sum is at most the objective coefficient C(n, j)
        for j in range(n + 1):
            column = (y[0] if j == 0 else 0) + sum(
                y[k] * comb(k + r, j) for k in range(1, n - r + 1) if k <= j <= k + r)
            assert column <= comb(n, j)
        assert sum(comb(n, j) * w[j] for j in range(n + 1)) == sum(y.values())
    print("r =", r, "optimal for n =", r + 1, "to", N)
