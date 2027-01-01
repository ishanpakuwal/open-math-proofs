"""Checks for the left half of Archer's Conjecture 3.11 with k = 3.
Usage: python3 -I check.py NMAX   (NMAX <= 9; n = 9 takes several minutes)
Uses the characterisation of Elizalde-Moore (arXiv 1711.05213), Definitions 3.1, 3.4, 3.5 and Theorem 3.6."""
import sys, os
from itertools import permutations
from math import comb
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from f import a, psi, Ip

def hat(p):
    n = len(p); h = [None]*(n+1)
    for i in range(n-1): h[p[i]] = p[i+1]
    return [h[v] for v in range(1, n+1)]

def mono(seq, s):
    v = [x for x in seq if x is not None]
    return all((v[i] < v[i+1]) if s == '+' else (v[i] > v[i+1]) for i in range(len(v)-1))

def segs(p, sig):
    """All sigma-segmentations (Definition 3.1, conditions (a)-(f))."""
    n = len(p); h = hat(p); k = len(sig); pn = p[-1]; res = []
    def rec(t, prev, E):
        if t == k-1:
            if mono(h[prev:n], sig[t]): res.append(tuple(E+[n]))
            return
        for e in range(prev, n+1):
            if e > prev and not mono(h[prev:e], sig[t]): break
            if e == pn: continue            # (f)
            rec(t+1, e, E+[e])
    rec(0, 0, [0])
    out = []
    t2 = tuple(p[-2:]); t3 = tuple(p[-3:])
    for E in res:
        if sig[0] == '+' and t2 == (2, 1) and E[1] != 0: continue                       # (b)
        if sig[-1] == '+' and t2 == (n-1, n) and E[k-1] != n-1: continue                # (c)
        if sig[0] == sig[-1] == '-' and t3 == (n-1, 1, n) and not (E[1] == 0 or E[k-1] == n-1): continue  # (d)
        if sig[0] == sig[-1] == '-' and t3 == (2, n, 1) and not (E[1] == 0 or E[k-1] == n): continue      # (e)
        out.append(E)
    return out

def zeta(p, E):
    k = len(E)-1; z = []
    for v in p[:-1]:
        for j in range(k):
            if E[j] < v <= E[j+1]: z.append(j); break
    return tuple(z)

def invalid_type(p, E):
    """None if valid (Definition 3.5), else (type, c)."""
    n = len(p); pn = p[-1]
    if pn in (1, n): return None
    z = zeta(p, E); pos = {v: i+1 for i, v in enumerate(p)}
    P = z[pos[pn+1]-1:]; Q = z[pos[pn-1]-1:]
    if P == Q+Q: return ('p=q^2', len(Q))
    if Q == P+P: return ('q=p^2', len(P))
    return None

def allow3(n): return a(n, 3) + 3**(n-2) - (n-1)*a(n, 2)        # |Allow_n(Sigma_3)| (Thm 6.9)
def I(n, sig):                                                    # Theorem 4.7
    k = len(sig)
    if sig[0] == sig[-1] == '+': return a(n, k) + (k-2)*k**(n-2)
    if sig[0] != sig[-1]: return a(n, k) + (k-1)*k**(n-2)
    return a(n, k) + (k*k-2)*k**(n-3)
def theta(n, k): return 2*sum(k**(n-1-2*c)*psi(k, c) for c in range(1, (n-1)//2+1))

SIGS = ['++-', '-++', '+-+', '-+-', '+--', '--+']
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
ok = True
for n in range(3, NMAX+1):
    A3 = allow3(n)
    for sig in SIGS:
        T = 0; valid = 0; allowed = 0; withseg = 0; ones = 0; keys = set(); inv = 0
        for p in permutations(range(1, n+1)):
            S = segs(p, sig); T += len(S)
            withseg += len(S) > 0; ones += len(S) == 1
            V = 0
            for E in S:
                t = invalid_type(p, E)
                if t is None: V += 1
                else:
                    inv += 1; key = (zeta(p, E),) + t
                    if key in keys: ok = False; print('INJECTIVITY FAILS', n, sig, p, E)
                    keys.add(key)
            valid += V; allowed += V > 0
        checks = [valid == I(n, sig), inv <= theta(n, 3), ones <= n, withseg <= (T+ones)/2, allowed <= A3]
        ok &= all(checks)
        print(n, sig, 'allowed', allowed, '|Allow(S3)|', A3, 'pairs', T, 'valid', valid, 'I_n', I(n, sig),
              'invalid', inv, 'bound', theta(n, 3), 'one-seg', ones, checks, flush=True)
# the inequality of Step 4 for 8 <= n <= 200, exactly
for n in range(8, 201):
    lhs = max(I(n, s) for s in SIGS) + theta(n, 3) + n
    if not lhs <= 2*allow3(n): ok = False; print('Step 4 fails at', n)
print('ALL CHECKS PASSED' if ok else 'SOME CHECK FAILED')
