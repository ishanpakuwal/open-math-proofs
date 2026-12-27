"""Checks of Conjecture 9 (Hamad and van der Kamp, arXiv:1412.5712) by direct computation.
Part 1: the paper's polynomials a_n, b_n (Eqs. (82), (83)) with alpha = 7/3 and u1, u3 set to fixed rationals
(so only u2 stays a variable; the unreduced polynomials grow too fast to go much further).
Part 2: u_n as an exact Laurent series in u2, with random rational u1, u3, for many more steps.
Indices start at 1 here, as in the paper: zeta is listed for n = 1, ..., 8."""
import sympy as sp, random
from fractions import Fraction as F
u1, u2, u3 = sp.symbols('u1 u2 u3')
zeta = [0, 1, 0, -1, -1, 2, -1, -1]
def mult(p):
    P = sp.Poly(p, u2); return min(m[0] for m in P.monoms())
alpha = sp.Rational(7, 3)
a = [None, sp.Rational(5, 3), u2, sp.Rational(-2, 7)]; b = [None, sp.Integer(1), sp.Integer(1), sp.Integer(1)]  # u1, u3 fixed rationals
ok = []
for n in range(4, 11):
    an = sp.expand(alpha*b[n-2]**2*b[n-1]**2*b[n-3] - a[n-2]*a[n-1]*a[n-3]*b[n-2]*b[n-1]
                   - a[n-2]**2*a[n-1]*b[n-1]*b[n-3] - a[n-2]*a[n-1]**2*b[n-2]*b[n-3])
    bn = sp.expand(b[n-2]*b[n-1]*b[n-3]*a[n-2]*a[n-1])
    a.append(an); b.append(bn)
for n in range(1, 11):
    d = mult(a[n]) - mult(b[n])
    ok.append(d == zeta[(n - 1) % 8])
    print('n =', n, ' m_a - m_b =', d, ' zeta =', zeta[(n - 1) % 8], flush=True)
print('part 1, polynomials (82), (83), n = 1..10:', all(ok))
# part 2
P = 40
def norm(x):
    v, c = x; k = 0
    while k < P and c[k] == 0: k += 1
    return (v + k, c[k:] + [F(0)] * k)
def mul(x, y):
    c = [F(0)] * P
    for i, s in enumerate(x[1]):
        if s:
            for j in range(P - i): c[i + j] += s * y[1][j]
    return norm((x[0] + y[0], c))
def inv(x):
    c = x[1]; r = [F(0)] * P; r[0] = 1 / c[0]
    for n in range(1, P): r[n] = -sum(c[k] * r[n - k] for k in range(1, n + 1)) / c[0]
    return (-x[0], r)
def add(x, y, s=1):
    v = min(x[0], y[0]); c = [F(0)] * P
    for i in range(P):
        if 0 <= i - (x[0] - v) < P: c[i] += x[1][i - (x[0] - v)]
        if 0 <= i - (y[0] - v) < P: c[i] += s * y[1][i - (y[0] - v)]
    return norm((v, c))
const = lambda q: (0, [F(q)] + [F(0)] * (P - 1))
random.seed(3); allok = True
for trial in range(3):
    al = const(F(random.randint(1, 20), random.randint(1, 20)))
    u = [None, const(F(random.randint(1, 50), random.randint(1, 50))), (1, [F(1)] + [F(0)] * (P - 1)), const(F(random.randint(1, 50), random.randint(1, 50)))]
    for n in range(4, 81):
        t = mul(al, inv(mul(u[n - 2], u[n - 1])))
        u.append(add(add(add(t, u[n - 3], -1), u[n - 2], -1), u[n - 1], -1))
    allok &= all(u[n][0] == zeta[(n - 1) % 8] for n in range(1, 81))
print('part 2, orders of u_n along u2 = 0, n = 1..80, three random starts:', allok)
