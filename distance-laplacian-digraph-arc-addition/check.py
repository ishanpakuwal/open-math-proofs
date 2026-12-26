"""Exact and exhaustive checks for the answer to Question 8.12 of Hogben-Reinhart
(arXiv 2103.00647): adding an arc can increase rho(D^L) of a strongly connected digraph.
D^L = T - D, T = diag(out-transmissions), rho = max |eigenvalue|."""
import itertools, numpy as np, sympy as sp, mpmath as mp
mp.mp.dps = 60
x = sp.symbols("x")

def dist(A):
    n = len(A); INF = 10**9
    D = np.where(A > 0, 1, INF); np.fill_diagonal(D, 0)
    for k in range(n): D = np.minimum(D, D[:, k:k+1] + D[k:k+1, :])
    return D

_cache = {}
def rho(D):
    """max |eigenvalue| of T - D: factor the integer char poly exactly (sympy),
    then find roots of each squarefree factor to 60 digits (mpmath)."""
    key = D.tobytes()
    if key not in _cache:
        M = sp.Matrix(D.tolist()); L = sp.diag(*[sum(M.row(i)) for i in range(len(D))]) - M
        best = mp.mpf(0)
        for f, _ in sp.factor_list(L.charpoly(x).as_expr())[1]:
            c = [int(t) for t in sp.Poly(f, x).all_coeffs()]
            if len(c) == 1: continue
            rs = [mp.mpf(-c[1]) / c[0]] if len(c) == 2 else mp.polyroots(c, maxsteps=2000, extraprec=300)
            best = max(best, max(abs(r) for r in rs))
        _cache[key] = best
    return _cache[key]

# 1. the 4-vertex example, exactly
A1 = np.zeros((4, 4), int)
for i, j in [(1, 0), (0, 2), (2, 1), (2, 3), (3, 2)]: A1[i, j] = 1
A2 = A1.copy(); A2[0, 1] = 1
for name, A in [("Gamma", A1), ("Gamma + (0,1)", A2)]:
    D = sp.Matrix(dist(A).tolist())
    L = sp.diag(*[sum(D.row(i)) for i in range(4)]) - D
    print(name, "distance matrix", D.tolist())
    print("   char poly of D^L:", sp.factor(L.charpoly(x).as_expr()))

# 2. exhaustive count over labelled digraphs on 3 and 4 vertices
for n in (3, 4):
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    tot = inc = 0
    for bits in itertools.product([0, 1], repeat=len(pairs)):
        A = np.zeros((n, n), int)
        for b, (i, j) in zip(bits, pairs): A[i, j] = b
        D = dist(A)
        if D.max() >= 10**9: continue
        r = rho(D)
        for (i, j) in pairs:
            if A[i, j] == 0:
                B = A.copy(); B[i, j] = 1; tot += 1
                if rho(dist(B)) - r > mp.mpf('1e-30'): inc += 1
    print(f"n={n}: {tot} arc additions to strongly connected labelled digraphs, {inc} increase rho(D^L)")

# 3. dicycle C_k plus a vertex k joined both ways to vertex 0: the best single arc to add
for k in range(3, 13):
    n = k + 1; A = np.zeros((n, n), int)
    for i in range(k): A[i, (i + 1) % k] = 1
    A[0, k] = A[k, 0] = 1
    r = rho(dist(A)); best = None
    for i in range(n):
        for j in range(n):
            if i != j and A[i, j] == 0:
                B = A.copy(); B[i, j] = 1; d = rho(dist(B)) - r
                if best is None or d > best[0]: best = (d, (i, j))
    print(f"k={k}: rho before {float(r):.4f}; best arc {best[1]} changes it by {float(best[0]):+.4f}")
