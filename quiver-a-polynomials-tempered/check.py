"""Independent computer check of Noshchenko's Conjecture 4.1 (arXiv 2007.15398) on small symmetric matrices.
A(x_1,x_2,y) is computed exactly by elimination, then specialised to x_1 = x_2 = x, and every root of every face polynomial
is tested to be a root of unity (the face polynomial must be a product of cyclotomic polynomials).
Also: for lambda_1 = 3 (not a root of unity) the property fails, as expected. Needs sympy and python-flint. About a minute."""
import sys, time
from math import gcd
from random import seed, uniform
from cmath import exp
import flint
from flint import fmpz_mpoly_ctx, fmpz_poly, Ordering
t0 = time.time()

def monic_factors_ok(coeffs):
    """is the integer polynomial (list of coefficients) a constant times a product of cyclotomic polynomials?"""
    f = fmpz_poly(coeffs)
    c, fs = f.factor()
    for g, _ in fs:
        if g.degree() > 0 and not g.is_cyclotomic(): return False
    return True

def faces(P):
    """face polynomials of the Newton polygon of a dict {(i,j): c}"""
    pts = sorted(P)
    out, seen = [], set()
    for p in pts:
        for q in pts:
            if p < q:
                a, b = q[0]-p[0], q[1]-p[1]; g = gcd(a, b); a //= g; b //= g
                v = [(u[0]-p[0])*b-(u[1]-p[1])*a for u in pts]
                if all(w >= 0 for w in v) or all(w <= 0 for w in v):
                    E = tuple(u for u, w in zip(pts, v) if w == 0)
                    if E in seen: continue
                    seen.add(E); o = E[0]
                    f = {}
                    for u in E: f[((u[0]-o[0])//a) if a else ((u[1]-o[1])//b)] = P[u]
                    out.append([f.get(k, 0) for k in range(max(f)+1)])
    return out

ctx = fmpz_mpoly_ctx.get(['z', 'x1', 'x2', 'y'], Ordering.lex)
z, x1, x2, y = ctx.gens()

def clear(terms):
    """sum of c * z^a y^b * (x-monomial), exponents may be negative; common monomial removed"""
    ma = min(t[1] for t in terms); mb = min(t[2] for t in terms)
    r = 0*z
    for c, a, b, w in terms: r += c * z**(a-ma) * y**(b-mb) * w
    return r

def A2(C):
    """A(x1,x2,y) for a 2x2 matrix, with z1 = z, z2 = y/z"""
    (a, b), (_, d) = C
    one = 0*z + 1
    F1 = clear([(1, 1, 0, one), (-1, 0, 0, one), ((-1)**(a % 2), a-b, b, x1)])
    F2 = clear([(1, -1, 1, one), (-1, 0, 0, one), ((-1)**(d % 2), b-d, d, x2)])
    R = F1.resultant(F2, 'z')
    # numerical points of the hypersurface select the right factor
    seed(1); good = None
    _, fs = R.factor()
    pts = []
    for _ in range(4):
        z1, z2 = [uniform(.7, 1.4)*exp(1j*uniform(0, 6)) for _ in range(2)]
        pts.append(((-1)**a*(1-z1)*z1**(-a)*z2**(-b), (-1)**d*(1-z2)*z1**(-b)*z2**(-d), z1*z2))
    res = []
    for g, _ in fs:
        T = [(e, int(c)) for e, c in g.terms()]
        ok = True
        for X1, X2, Y in pts:
            vals = [c * X1**int(e[1]) * X2**int(e[2]) * Y**int(e[3]) for e, c in T]
            if abs(sum(vals)) > 1e-7*max(abs(v) for v in vals) or any(int(e[0]) for e, _ in T): ok = False
        if ok: res.append(g)
    assert len(res) == 1, (C, res)
    return res[0]

def spec(A, l1=1, l2=1):
    P = {}
    for e, c in A.terms():
        k = (int(e[1])+int(e[2]), int(e[3]))
        P[k] = P.get(k, 0) + int(c) * l1**int(e[1]) * l2**int(e[2])
    return {k: v for k, v in P.items() if v}

R = range(-4, 7)
n = nf = 0; big = 0; bad = []; shown = 0
for a in R:
    for d in R:
        if d < a: continue
        for b in R:
            C = [[a, b], [b, d]]
            A = A2(C); P = spec(A)
            assert P
            fs = faces(P); n += 1; nf += len(fs); big = max(big, len(P))
            if not all(monic_factors_ok(f) for f in fs): bad.append(C)
            # lambda = (-1, 1) as well
            if not all(monic_factors_ok(f) for f in faces(spec(A, -1, 1))): bad.append((C, 'sign'))
    print(f'first entry {a}: {n} matrices so far, {nf} face polynomials, exceptions {bad}  [{time.time()-t0:.0f} s]', flush=True)
print('largest A(x,y): %d monomials' % big)
# three vertices, by two elimination steps
ctx3 = fmpz_mpoly_ctx.get(['u', 'v', 'a1', 'a2', 'a3', 'y'], Ordering.lex)
G = ctx3.gens()
def A3(C):
    """A(x1,x2,x3,y) for a 3x3 matrix, with z1 = u, z2 = v, z3 = y/(uv)"""
    one = 0*G[0] + 1
    F = []
    for i in range(3):
        c1, c2, c3 = C[i]
        zi = [(1, 0, 0), (0, 1, 0), (-1, -1, 1)][i]
        T = [(1, zi, one), (-1, (0, 0, 0), one), ((-1)**(C[i][i] % 2), (c1-c3, c2-c3, c3), G[2+i])]
        lo = [min(t[1][k] for t in T) for k in range(3)]
        r = 0*G[0]
        for c, e, w in T: r += c * G[0]**(e[0]-lo[0]) * G[1]**(e[1]-lo[1]) * G[5]**(e[2]-lo[2]) * w
        F.append(r)
    pts = []
    seed(2)
    for _ in range(3):
        Z = [uniform(.8, 1.25)*exp(1j*uniform(0, 6)) for _ in range(3)]
        X = [(-1)**C[i][i]*(1-Z[i])*Z[0]**(-C[i][0])*Z[1]**(-C[i][1])*Z[2]**(-C[i][2]) for i in range(3)]
        pts.append(Z[:2]+X+[Z[0]*Z[1]*Z[2]])
    def pick(R):
        res = []
        for g, _ in R.factor()[1]:
            T = [([int(k) for k in e], int(c)) for e, c in g.terms()]
            ok = True
            for p in pts:
                vals = []
                for e, c in T:
                    t = c
                    for b, k in zip(p, e): t *= b**k
                    vals.append(t)
                if abs(sum(vals)) > 1e-7*max(abs(v) for v in vals): ok = False
            if ok: res.append(g)
        assert len(res) == 1, C
        return res[0]
    F = [pick(f) for f in F]
    with_u = [f for f in F if any(int(e[0]) for e, _ in f.terms())]
    no_u = [f for f in F if f not in with_u]
    H = no_u + [pick(with_u[0].resultant(f, 'u')) for f in with_u[1:]]
    with_v = [f for f in H if any(int(e[1]) for e, _ in f.terms())]
    if len(with_v) < 2: return None
    A = pick(with_v[0].resultant(with_v[1], 'v'))
    return None if any(int(e[0]) or int(e[1]) for e, _ in A.terms()) else A

n3 = nf3 = big3 = 0; bad3 = []
for C in [[[1,0,0],[0,1,0],[0,0,1]], [[1,1,0],[1,1,0],[0,0,1]], [[0,1,0],[1,0,1],[0,1,0]], [[0,1,1],[1,0,1],[1,1,0]],
          [[1,1,0],[1,0,1],[0,1,1]], [[2,1,0],[1,1,0],[0,0,1]], [[0,0,1],[0,1,1],[1,1,2]], [[-1,0,0],[0,1,1],[0,1,0]],
          [[1,1,1],[1,1,0],[1,0,-1]], [[0,-1,0],[-1,1,0],[0,0,1]], [[2,0,0],[0,2,0],[0,0,1]], [[1,1,1],[1,2,1],[1,1,0]]]:
    if time.time()-t0 > 70: print('time limit, remaining three-vertex cases skipped'); break
    A = A3(C)
    if A is None: print('  elimination order fails for', C); continue
    P = {}
    for e, c in A.terms():
        k = (int(e[2])+int(e[3])+int(e[4]), int(e[5])); P[k] = P.get(k, 0)+int(c)
    P = {k: v for k, v in P.items() if v}
    assert P
    fs = faces(P); n3 += 1; nf3 += len(fs); big3 = max(big3, len(P))
    if not all(monic_factors_ok(f) for f in fs): bad3.append(C)
print(f'three vertices: {n3} matrices, {nf3} face polynomials, exceptions {bad3}, largest {big3} monomials  [{time.time()-t0:.0f} s]', flush=True)
# one vertex: A(x,y) = y - 1 + (-1)^a x y^a
for a in range(-6, 8):
    s = (-1)**(a % 2); m = min(0, a)
    P = {}
    for k, c in (((0, 1-m), 1), ((0, -m), -1), ((1, a-m), s)): P[k] = P.get(k, 0)+c
    assert all(monic_factors_ok(f) for f in faces(P))
print('one-vertex quivers -6..7: tempered')
A = A2([[2, 1], [1, 0]])
print('lambda = (3,1) breaks it, as expected:', [f for f in faces(spec(A, 3, 1)) if not monic_factors_ok(f)])
