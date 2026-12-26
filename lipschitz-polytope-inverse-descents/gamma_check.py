"""Extra observations for ranked posets (P with 0-hat adjoined ranked), using check.py's helpers:
(1) tau -> n+1-tau maps DC(P) to itself and sends ides to n-1-ides (proved in writeup.md);
(2) the h*-polynomial sum_{DC(P)} z^ides is gamma-nonnegative (observed only).
All naturally labelled posets with n <= 6 elements."""
import itertools
from math import comb
src = open(__file__.replace('gamma_check.py', 'check.py')).read().split('total = 0')[0]
exec(src)

def ranked(n, rel):
    down = lower(n, rel); rk = {0: 0}
    for b in range(1, n+1):
        vals = {rk[a] + 1 for a in down[b]}
        if len(vals) > 1: return False
        rk[b] = vals.pop()
    return True

def gamma(h, d):
    h = [h.get(i, 0) for i in range(d+1)]; g = []
    for i in range(d//2 + 1):
        c = h[i]; g.append(c)
        for j in range(d - 2*i + 1): h[i+j] -= c * comb(d - 2*i, j)
    assert all(v == 0 for v in h)          # symmetric about (n-1)/2
    return g

tot = 0; nonneg = 0
for n in range(1, 7):
    for rel in all_posets(n):
        if not ranked(n, rel): continue
        down = lower(n, rel)
        DC = set()
        for perm in itertools.permutations(range(1, n+1)):
            if q_of(n, down, (0,) + perm) is not None: DC.add(perm)
        for perm in DC:                     # (1) reversal of values
            rev = tuple(n + 1 - v for v in perm)
            assert rev in DC
            inv = [0]*(n+1); invr = [0]*(n+1)
            for a in range(1, n+1): inv[perm[a-1]] = a; invr[rev[a-1]] = a
            ides = sum(inv[i] > inv[i+1] for i in range(1, n))
            idesr = sum(invr[i] > invr[i+1] for i in range(1, n))
            assert ides + idesr == n - 1
        GL, GI = gen_funcs(n, rel)
        g = gamma(GI, n - 1); tot += 1
        nonneg += min(g) >= 0
print(f"ranked naturally labelled posets with n <= 6: {tot}; reversal check passed; gamma-nonnegative: {nonneg}")
