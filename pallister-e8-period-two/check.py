"""Numerical check of Pallister's period-2 conjecture for the affine E8 frieze
(arXiv 1909.10306, Conjecture "period2conjecture") and of the identities used in the proof.
Exact rational arithmetic, random positive integer initial values."""
from fractions import Fraction as Fr
import random

def orbit(init, N):
    """Frieze from time 0 to N, with the paper's recurrences (Section on the affine E8 quiver)."""
    S = [dict(init)]
    for _ in range(N):
        o = S[-1]; x = {}
        x['a'] = (1 + o['b']) / o['a']
        x['c'] = (1 + o['b'] * o['d']) / o['c']
        x['e'] = (1 + o['d'] * o['f']) / o['e']
        x['g'] = (1 + o['f']) / o['g']
        x['h'] = (1 + o['f'] * o['i']) / o['h']
        x['b'] = (1 + x['a'] * x['c']) / o['b']
        x['d'] = (1 + x['c'] * x['e']) / o['d']
        x['f'] = (1 + x['e'] * x['g'] * x['h']) / o['f']
        x['i'] = (1 + x['h']) / o['i']
        S.append(x)
    return S

ok = True
for seed in range(3):
    random.seed(seed)
    init = {k: Fr(random.randint(1, 9)) for k in 'abcdefghi'}
    S = orbit(init, 70)
    a = lambda n: S[n]['a']; b = lambda n: S[n]['b']; i = lambda n: S[n]['i']
    Kt = lambda n: (a(n + 30) + a(n)) / a(n + 15)          # Pallister's K-tilde
    J = lambda n: a(n) * a(n + 7) - i(n + 3)                 # period 5
    Kq = lambda n: a(n) * a(n + 11) - b(n + 5)               # period 3
    W = lambda n: a(n) * a(n + 17) - a(n + 2) * a(n + 15)
    for n in range(0, 24):
        checks = {
            'conjecture: Kt(n+2) = Kt(n)': Kt(n + 2) == Kt(n),
            'Kt is not constant': Kt(n + 1) != Kt(n),
            'J(n+5) = J(n)': J(n + 5) == J(n),
            'Kq(n+3) = Kq(n)': Kq(n + 3) == Kq(n),
            'a(n+12)+a(n) = J(n) a(n+6)': a(n + 12) + a(n) == J(n) * a(n + 6),
            'Kq(n) = (a(n+20)+a(n))/a(n+10)': Kq(n) == (a(n + 20) + a(n)) / a(n + 10),
            'key: W(n) = 1 + J(n)Kq(n) - J(n+2)J(n+3)': W(n) == 1 + J(n) * Kq(n) - J(n + 2) * J(n + 3),
            'W(n+15) = W(n)': W(n + 15) == W(n),
        }
        for name, v in checks.items():
            if not v:
                ok = False; print('FAIL', seed, n, name)
    print('seed', seed, 'initial values', [int(init[k]) for k in 'abcdefghi'], 'checked n = 0..23')
print('ALL CHECKS PASSED' if ok else 'SOME CHECK FAILED')
