# Independent exact check of Pallister's affine E7 conjecture and the identities used in the proof.
from fractions import Fraction as Fr
import random
def orbit(seed, N=60, back=30):
    rnd = random.Random(seed)
    s = {k: Fr(rnd.randint(1, 9), rnd.randint(1, 9)) for k in 'abcdefgh'}
    def fwd(o):
        x = {}
        x['a'] = (1 + o['b']) / o['a']; x['c'] = (1 + o['b']*o['d']) / o['c']
        x['e'] = (1 + o['d']) / o['e']; x['f'] = (1 + o['d']*o['g']) / o['f']
        x['h'] = (1 + o['g']) / o['h']
        x['b'] = (1 + x['a']*x['c']) / o['b']; x['d'] = (1 + x['c']*x['e']*x['f']) / o['d']
        x['g'] = (1 + x['f']*x['h']) / o['g']
        return x
    def bwd(o):
        x = {}
        x['b'] = (1 + o['a']*o['c']) / o['b']; x['d'] = (1 + o['c']*o['e']*o['f']) / o['d']
        x['g'] = (1 + o['f']*o['h']) / o['g']
        x['a'] = (1 + x['b']) / o['a']; x['c'] = (1 + x['b']*x['d']) / o['c']
        x['e'] = (1 + x['d']) / o['e']; x['f'] = (1 + x['d']*x['g']) / o['f']
        x['h'] = (1 + x['g']) / o['h']
        return x
    S = {0: s}
    for n in range(N): S[n+1] = fwd(S[n])
    for n in range(0, -back, -1): S[n-1] = bwd(S[n])
    return {k: (lambda k: lambda n: S[n][k])(k) for k in 'abcdefgh'}
ok = True
for seed in range(3):
    V = orbit(seed); a, b, e, g, h = V['a'], V['b'], V['e'], V['g'], V['h']
    Kq = lambda n: a(n)*a(n+5) - g(n+2)
    J = lambda n: a(n)*h(n+4) - e(n+2)
    Kt = lambda n: a(n)*h(n+7) - h(n+3)*a(n+4)
    for n in range(-10, 24):
        checks = {
          'conjecture': Kt(n) == (a(n+12) + a(n)) / h(n+6),
          'Kt period 2': Kt(n+2) == Kt(n),
          'lin': a(n) + a(n+8) == Kq(n)*a(n+4),
          'Kq period 3': Kq(n+3) == Kq(n),
          'Kq sigma': Kq(n) == h(n)*h(n+5) - b(n+2),
          'J period 4': J(n+4) == J(n),
          'sigma J': h(n)*a(n+4) - e(n+2) == J(n+2),
          'lin6': a(n) + a(n+6) == J(n)*h(n+3),
          'product identity': a(n)*a(n+9) - h(n+3)*h(n+6) == Kq(n)*Kq(n+1) - 1,
        }
        for k, v in checks.items():
            if not v: ok = False; print('FAIL', seed, n, k)
print('ALL CHECKS PASSED' if ok else 'SOME CHECKS FAILED')
