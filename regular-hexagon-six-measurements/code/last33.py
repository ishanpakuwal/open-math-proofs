"""Exact flexes for the 33 classes (out of the 1.46 million the lemmas removed) where the certificate search
failed. Three families, each verified with exact rational arithmetic in sympy:
 T  translate a proper subset U of the vertices along a direction e parallel to a line of H;
 A  apply the shear x -> x + s (w.x) v, v the common direction of the measured segments, w perpendicular to v
    (affine, so every parallelism is kept; it fixes v, so the measured lengths are kept);
 C  put the vertices on the unit circle with three diameters (rational parametrisation of the circle).
Measurement values are compared exactly: squared distance; for an angle at a vertex dot/|cross| (cot of the
unsigned angle, cross != 0); for two lines cross/dot or, if dot = 0, dot/cross (line angle mod pi)."""
import sympy as sp, itertools
s, u = sp.symbols('s u')
r3 = sp.sqrt(3)
H = [sp.Matrix([1, 0]), sp.Matrix([sp.Rational(1,2), r3/2]), sp.Matrix([-sp.Rational(1,2), r3/2]),
     sp.Matrix([-1, 0]), sp.Matrix([-sp.Rational(1,2), -r3/2]), sp.Matrix([sp.Rational(1,2), -r3/2])]
MS = [('d', i, j) for i, j in itertools.combinations(range(6), 2)]
MS += [('a', j, i, k) for j in range(6) for i, k in itertools.combinations([t for t in range(6) if t != j], 2)]
SEG = list(itertools.combinations(range(6), 2))
MS += [('g', a, b, c, d) for (a, b), (c, d) in itertools.combinations(SEG, 2) if len({a, b, c, d}) == 4]
def cr(a, b): return a[0]*b[1]-a[1]*b[0]
def dt(a, b): return a[0]*b[0]+a[1]*b[1]
def key(m, X):
    if m[0] == 'd': w = X[m[1]]-X[m[2]]; return ('d', sp.simplify(dt(w, w)))
    if m[0] == 'a':
        a = X[m[2]]-X[m[1]]; b = X[m[3]]-X[m[1]]; c = cr(a, b)
        return ('a', sp.simplify(dt(a, b)/sp.Abs(c)) if c.is_number else sp.simplify(dt(a, b)**2/c**2), sp.simplify(dt(a, b)))
    a = X[m[2]]-X[m[1]]; b = X[m[4]]-X[m[3]]; d = sp.simplify(dt(a, b))
    return ('g', sp.simplify(cr(a, b)/d)) if d != 0 else ('g0', sp.simplify(dt(a, b)/cr(a, b)))
def same(des, X, par, at):
    for m in des:
        k1, k0 = key(m, X), key(m, H)
        if m[0] == 'a':   # cot^2 equal and dot of the same sign (angle in (0,pi) fixed), cross nonzero
            if sp.simplify(k1[1]-k0[1]) != 0 or sp.sign(k1[2].subs(par, at)) != sp.sign(k0[2]): return False
            a = X[m[2]]-X[m[1]]; b = X[m[3]]-X[m[1]]
            if sp.simplify(cr(a, b)).subs(par, at) == 0: return False
        elif k1[0] != k0[0] or sp.simplify(k1[1]-k0[1]) != 0: return False
    return True
def noncongruent(X):
    return any(sp.simplify(dt(X[i]-X[j], X[i]-X[j]) - dt(H[i]-H[j], H[i]-H[j])) != 0 for i, j in SEG)
def dirs():
    for k in range(6): yield sp.Matrix([sp.cos(sp.pi*k/6), sp.sin(sp.pi*k/6)])
def try_T(des):
    for r in range(1, 6):
        for U in itertools.combinations(range(6), r):
            for e in dirs():
                X = [H[k] + (s*e if k in U else sp.zeros(2, 1)) for k in range(6)]
                if same(des, X, s, sp.Rational(1, 100)) and noncongruent(X): return 'T U=%s e=%s' % (U, list(e))
def try_A(des):
    vs = [H[m[1]]-H[m[2]] for m in des if m[0] == 'd']
    if any(m[0] == 'a' for m in des) or any(cr(vs[0], v) != 0 for v in vs): return None
    v = vs[0]; w = sp.Matrix([-v[1], v[0]])
    X = [H[k] + s*dt(w, H[k])*v for k in range(6)]
    if same(des, X, s, sp.Rational(1, 100)) and noncongruent(X): return 'A shear along %s' % list(v)
def try_C(des):
    # unit circle, rational parametrisation; A0=(1,0), A3=-A0, A1 and A4 as in H if d01/d04 are measured, else
    # A1 = p(u), A4 = -A1; A2 = p(u) (or p(u') ...), A5 = -A2
    p = sp.Matrix([(1-u**2)/(1+u**2), 2*u/(1+u**2)])
    for X in ([H[0], H[1], p, H[3], H[4], -p], [H[0], p, H[2], H[3], -p, H[5]]):
        if same(des, X, u, sp.Rational(3, 2)) and noncongruent(X): return 'C circle with three diameters'
out = []
for l in open('f33.txt'):
    des = [MS[int(i)] for i in l.split('|')[0].split()]
    res = try_T(des) or try_A(des) or try_C(des)
    print(res, des); out.append(res)
print('covered', sum(1 for r in out if r), 'of', len(out))
