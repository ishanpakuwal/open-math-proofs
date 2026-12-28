"""Exact check of the coefficient formula for the Carlitz tower f(Y) = Y.
h_i = g o g o ... o g (i times), g(X) = sum_{k=0}^{q-1} Y^k X^(q-k) = X (X - Y)^(q-1) over F_p.
For each j, N = q^i - j with base-q digits d_0..d_{i-1}:
 * printed Conjecture 6.11 (Kunzer-Wirsing): zero iff some d_{k+1} < d_k or v_p(d_{k+1}) > v_p(d_k);
   otherwise lowest Y-power = sum of digits.
 * corrected statement (Theorem 2): zero iff some binom(d_{k+1}, d_k) = 0 mod p;
   otherwise lowest Y-power = sum of digits, with coefficient multinomial(q-1; n) * (+-1).
Usage: python3 check.py p q i
"""
import sys
from math import comb
p, q, I = map(int, sys.argv[1:4])
def mul(A, B):
    C = {}
    for j1, a in A.items():
        for j2, b in B.items():
            d = C.setdefault(j1 + j2, {})
            for e1, c1 in a.items():
                for e2, c2 in b.items():
                    d[e1 + e2] = (d.get(e1 + e2, 0) + c1 * c2) % p
    return {j: {e: c for e, c in d.items() if c} for j, d in C.items()}
g = {q - k: {k: 1} for k in range(q)}
def compose(H):
    res = {}; P = {0: {0: 1}}
    for j in range(max(H) + 1):
        if j in H:
            for J, d in P.items():
                r = res.setdefault(J, {})
                for e, c in d.items():
                    for e2, c2 in H[j].items():
                        r[e + e2] = (r.get(e + e2, 0) + c * c2) % p
        P = mul(P, g)
    return {J: {e: c for e, c in d.items() if c} for J, d in res.items()}
h = g
for _ in range(2, I + 1):
    h = compose(h)
def vp(d):
    if d == 0: return 10**9
    v = 0
    while d % p == 0: d //= p; v += 1
    return v
bad_printed = []; bad_thm = 0
for j in range(1, q**I + 1):
    N = q**I - j; ds = [(N // q**k) % q for k in range(I)]
    a = {e: c for e, c in h.get(j, {}).items() if c}
    actual = min(a) if a else None
    printed_zero = any(ds[k+1] < ds[k] or vp(ds[k+1]) > vp(ds[k]) for k in range(I - 1))
    thm_zero = any(comb(ds[k+1], ds[k]) % p == 0 for k in range(I - 1))
    if (actual is None) != printed_zero or (actual is not None and actual != sum(ds)):
        bad_printed.append((j, ds, 'predicted zero' if printed_zero else 'predicted v=%d' % sum(ds), actual))
    if (actual is None) != thm_zero or (actual is not None and actual != sum(ds)):
        bad_thm += 1
print('p=%d q=%d i=%d: printed conjecture fails at %d indices; corrected statement fails at %d' % (p, q, I, len(bad_printed), bad_thm))
for b in bad_printed[:5]:
    print('  j=%d digits(low first)=%s %s, actual lowest Y-power: %s' % b)
