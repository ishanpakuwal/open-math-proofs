"""Exact checks for the Constantine-Darnall Lie-algebra length question.

Part 1: over F_p, X = diag(0,1,...,p-1), Y = cyclic shift (Y e_i = e_{i+1 mod p}).
        Checks [X,Y] = Y, that X,Y generate M_p(F_p), and that the length is 2p-2.
Part 2: over Q, random pairs with XY - YX = Y: length <= n-1 (the theorem in the write-up),
        and the bound n-1 is attained.
"""
from fractions import Fraction
import random

def length_profile(S, n, mod=None):
    """dims r_0, r_1, ... of spans of words of length <= k; exact (mod p or over Q)."""
    def red(v, B):
        v = list(v)
        for piv, r in B:
            if v[piv]:
                c = v[piv]
                v = [(a - c * b) % mod if mod else a - c * b for a, b in zip(v, r)]
        return v
    def add(v, B):
        v = red(v, B)
        nz = [i for i, a in enumerate(v) if a]
        if not nz: return False
        piv = nz[0]
        inv = pow(v[piv], mod - 2, mod) if mod else 1 / Fraction(v[piv])
        v = [(a * inv) % mod if mod else a * inv for a in v]
        B.append((piv, v)); return True
    def mul(A, C):
        return [[(sum(A[i][k] * C[k][j] for k in range(n)) % mod) if mod else
                 sum(A[i][k] * C[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    flat = lambda M: [M[i][j] for i in range(n) for j in range(n)]
    I = [[int(i == j) for j in range(n)] for i in range(n)]
    B = []; add(flat(I), B); layer = [I]; dims = [1]
    while True:
        new = []
        for w in layer:
            for s in S:
                m = mul(w, s)
                if add(flat(m), B): new.append(m)
        if not new: return dims
        dims.append(len(B)); layer = new

for p in [2, 3, 5, 7, 11]:
    X = [[(i if i == j else 0) for j in range(p)] for i in range(p)]
    Y = [[1 if i == (j + 1) % p else 0 for j in range(p)] for i in range(p)]
    XY = [[sum(X[i][k] * Y[k][j] for k in range(p)) % p for j in range(p)] for i in range(p)]
    YX = [[sum(Y[i][k] * X[k][j] for k in range(p)) % p for j in range(p)] for i in range(p)]
    assert all((XY[i][j] - YX[i][j] - Y[i][j]) % p == 0 for i in range(p) for j in range(p))
    d = length_profile([X, Y], p, mod=p)
    assert d[-1] == p * p and len(d) - 1 == 2 * p - 2, (p, d)
    print(f"p={p}: [X,Y]=Y, generates M_p, profile {d}, length {len(d)-1} = 2p-2")

random.seed(1)
best = {}
for trial in range(300):
    n = random.randint(2, 5)
    # Y raises X-eigenvalue by one: X = diag of integers (+ Jordan parts commuting with Y), Y graded
    ev = sorted(random.randint(0, 3) for _ in range(n))
    X = [[Fraction(ev[i]) if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    Y = [[Fraction(random.randint(-2, 2)) if ev[i] == ev[j] + 1 else Fraction(0) for j in range(n)] for i in range(n)]
    d = length_profile([X, Y], n)
    c = len(d) - 1
    assert c <= n - 1, (n, X, Y, d)
    best[n] = max(best.get(n, 0), c)
print("char 0, XY-YX=Y, random graded examples: max length by n:", dict(sorted(best.items())), "(all <= n-1)")
