"""Exact check of  sum_D s(D) f(D,E,k) = k! S(n,k) s(E)  and  sum_D s(D) R(D,E) = 0
for web worlds of unlabelled diagrams.  A web is given by its connected pieces ("blocks");
each block lists the Wilson lines it is attached to (a line may be repeated)."""
import itertools as it, math, sys
from fractions import Fraction as F
from collections import Counter

def web(blocks):
    n = len(blocks); V = [(b, i, l) for b, ls in enumerate(blocks) for i, l in enumerate(ls)]
    lines = sorted({l for _, _, l in V})
    per = [[v for v in V if v[2] == l] for l in lines]
    # relabelings that exchange blocks with the same attachments (identical gluons)
    G = [g for g in it.permutations(range(n)) if all(blocks[g[b]] == blocks[b] for b in range(n))]
    canon = lambda D: min(tuple(tuple((g[b], i, l) for b, i, l in L) for L in D) for g in G)
    diags = {canon(D) for D in it.product(*[list(it.permutations(p)) for p in per])}
    def s(D):   # orders in which the blocks can be shrunk one by one (linear extensions)
        c = 0
        for p in it.permutations(range(n)):
            r = {b: i for i, b in enumerate(p)}
            c += all(r[x[0]] <= r[y[0]] for L in D for x, y in it.combinations(L, 2))
        return c
    S = {D: s(D) for D in diags}
    f = {k: Counter() for k in range(1, n+1)}
    for D in diags:
        for k in range(1, n+1):
            for c in it.product(range(k), repeat=n):
                if len(set(c)) < k: continue
                E = canon(tuple(tuple(sorted(L, key=lambda v: c[v[0]])) for L in D))
                f[k][D, E] += 1
    surj = lambda k: sum((-1)**i*math.comb(k, i)*(k-i)**n for i in range(k+1))
    ok = True
    for E in diags:
        tot = F(0)
        for k in range(1, n+1):
            x = sum(S[D]*f[k][D, E] for D in diags)
            ok &= x == surj(k)*S[E]; tot += F((-1)**(k-1), k)*x
        ok &= tot == 0
    print(blocks, 'diagrams', len(diags), 'not fully reducible', sum(v == 0 for v in S.values()), 'OK' if ok else 'FAIL')
    return ok
tests = [[(1,2),(1,2)], [(1,2),(2,3)], [(1,2),(2,3),(3,4)], [(1,2),(2,3),(1,3)], [(1,2)]*3, [(1,2),(1,2),(2,3)],
         [(1,2,3),(1,2)], [(1,1,2),(1,2)], [(1,1),(1,2),(1,3)], [(1,2,3),(1,2,3)], [(1,2,3),(1,2),(3,4)],
         [(1,2),(2,3),(3,4),(4,5)], [(1,2),(1,3),(1,4),(1,5)], [(1,2),(2,3),(3,1),(3,4)]]
assert all([web(t) for t in tests]); print('all identities hold')
