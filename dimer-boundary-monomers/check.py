"""Exact checks for the dimer divisibility result (Allegra, arXiv:1410.4131, Sec. 5.2). Integer arithmetic only."""
import sympy as sp, random
from math import isqrt
from functools import lru_cache
random.seed(3)

def coverings(L, R):
    """Number of dimer coverings of the L x L square with the sites (row, column) in R empty: plain counting, no signs."""
    full = [sum(1 << c for c in range(L) if (r, c) in R) for r in range(L)]
    @lru_cache(None)
    def f(r, occ, c):
        if r == L: return int(occ == 0)
        if c == L: return f(r + 1, occ >> L, 0)
        if occ >> c & 1 or full[r] >> c & 1:
            return 0 if occ >> c & 1 and full[r] >> c & 1 else f(r, occ & ~(1 << c), c + 1)
        t = f(r, occ | 1 << (L + c), c + 1)
        if c + 1 < L and not occ >> (c + 1) & 1 and not full[r] >> (c + 1) & 1: t += f(r, occ, c + 2)
        return t
    return f(0, 0, 0)

def g_resultant(L):
    x, z = sp.symbols('x z'); a, b = sp.Integer(1), x
    for _ in range(L - 1): a, b = b, sp.expand(x * b - a)
    w = sp.Poly(b, x); n = L // 2; c = [w.coeff_monomial(x ** (2 * i)) for i in range(n + 1)]
    p = sum(c[i] * z ** (i // 2) for i in range(0, n + 1, 2)); q = sum(c[i] * z ** (i // 2) for i in range(1, n + 1, 2))
    P, Q = sp.Poly(p, z), sp.Poly(q, z)
    if P.degree() == 0: return abs(int(P.LC())) ** Q.degree()
    if Q.degree() == 0: return abs(int(Q.LC())) ** P.degree()
    return abs(int(sp.resultant(p, q, z)))

def kdet(L, R):
    S = [(r, c) for r in range(L) for c in range(L) if (r, c) not in R]
    B = [s for s in S if sum(s) % 2 == 0]; W = [s for s in S if sum(s) % 2]
    if len(B) != len(W): return 0
    e = lambda p, q: 1 if p[0] == q[0] and abs(p[1] - q[1]) == 1 else (-1) ** p[1] if p[1] == q[1] and abs(p[0] - q[0]) == 1 else 0
    return abs(int(sp.Matrix(len(B), len(W), lambda i, j: e(B[i], W[j])).det())) if B else 1

if __name__ == "__main__":
    print("1. count = 2^n g^2 with g the resultant, and 2^(n-1) g divides the count with two empty boundary sites")
    for L in (2, 4, 6, 8, 10):
        n = L // 2; g = g_resultant(L); bd = [(r, c) for r in range(L) for c in range(L) if r in (0, L - 1) or c in (0, L - 1)]
        pairs = [(u, v) for i, u in enumerate(bd) for v in bd[i + 1:]]
        ok = all(coverings(L, frozenset(p)) % (2 ** (n - 1) * g) == 0 for p in pairs)
        half = any(coverings(L, frozenset(p)) % (2 ** n * g) for p in pairs)
        print(f"   L={L}: g={g}, count ok {coverings(L, frozenset()) == 2 ** n * g * g}, all {len(pairs)} boundary pairs divisible {ok}, power of 2 sharp {half}")
    print("2. two empty sites anywhere, L=6: how many pairs with a covering are NOT divisible by g?")
    L = 6; g = g_resultant(L); s = [(r, c) for r in range(L) for c in range(L)]
    v = [coverings(L, frozenset((a, b))) for i, a in enumerate(s) for b in s[i + 1:]]
    print("  ", sum(1 for x in v if x % g), "of", sum(1 for x in v if x))
    print("3. the assumption used in Lean (Kasteleyn): count = |det| for sets of empty boundary sites")
    for L, N in ((2, 16), (4, 700), (6, 60)):
        bd = [(r, c) for r in range(L) for c in range(L) if r in (0, L - 1) or c in (0, L - 1)]; bad = nz = 0
        for t in range(N):
            R = frozenset(b for i, b in enumerate(bd) if t >> i & 1) if L == 2 else frozenset(random.sample(bd, random.randrange(0, 9)))
            q = coverings(L, R); nz += q > 0; bad += q != kdet(L, R)
        print(f"   L={L}: {N} sets, {nz} with a covering, mismatches {bad}")
