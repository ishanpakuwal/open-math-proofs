"""Checks for the proof that F_n(alpha) and F_n(beta) are congruent only if
F_n(beta) = F_n(alpha) or its complement (O'Bryant 2004, Section 4).
Exact rational arithmetic throughout."""
from fractions import Fraction as Fr
from itertools import combinations
from math import floor
import sys

def farey(n):
    return sorted({Fr(p, q) for q in range(1, n + 1) for p in range(q + 1)})

def mids(n):
    f = farey(n)
    return [(a + b) / 2 for a, b in zip(f, f[1:])]

def factor_set(a, n):
    """Length-n factors of the mechanical words of slope a: one per arc of the
    circle cut at the points {-k a}, k = 0..n (a is interior to a Farey interval)."""
    pts = sorted({(-k * a) % 1 for k in range(n + 1)})
    out = set()
    for x, y in zip(pts, pts[1:] + [pts[0] + 1]):
        r = (x + y) / 2
        out.add(tuple(floor((i + 1) * a + r) - floor(i * a + r) for i in range(n)))
    return out

def ham(u, v):
    return sum(x != y for x, y in zip(u, v))

def G_direct(F):
    return sum(ham(u, v) for u, v in combinations(sorted(F), 2))

def c(a, n, k):
    return floor((k + 1) * a) - floor((k - n) * a)

def G_formula(a, n):
    return sum(c(a, n, k) * (n + 1 - c(a, n, k)) for k in range(n))

N1 = int(sys.argv[1]) if len(sys.argv) > 1 else 30
N2 = int(sys.argv[2]) if len(sys.argv) > 2 else 200
# (a) brute force: n+1 distinct factors, column counts c_k, G formula, complement symmetry
for n in range(1, N1 + 1):
    for a in mids(n):
        F = factor_set(a, n)
        assert len(F) == n + 1
        for k in range(n):
            assert sum(w[k] for w in F) == c(a, n, k)
        assert G_direct(F) == G_formula(a, n)
        assert factor_set(1 - a, n) == {tuple(1 - x for x in w) for w in F}
    # factor sets of different Farey intervals differ
    assert len({frozenset(factor_set(a, n)) for a in mids(n)}) == len(mids(n))
print(f"(a) factor sets, column counts and G formula agree for n <= {N1}")
# (b) G strictly increasing across Farey intervals in (0, 1/2), and c_k <= floor((n+1)/2)
for n in range(1, N2 + 1):
    ms = [a for a in mids(n) if a < Fr(1, 2)]
    vals = [G_formula(a, n) for a in ms]
    assert all(x < y for x, y in zip(vals, vals[1:])), n
    assert all(c(a, n, k) <= (n + 1) // 2 for a in ms for k in range(n))
print(f"(b) G strictly increasing on (0,1/2) and c_k <= floor((n+1)/2) for n <= {N2}")
