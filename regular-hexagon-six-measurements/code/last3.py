"""The last three classes: exact translation flexes, verified symbolically (sympy)."""
import sympy as sp
t = sp.symbols('t', real=True)
s3 = sp.sqrt(3)
H = [sp.Matrix([1, 0]), sp.Matrix([sp.Rational(1, 2), s3/2]), sp.Matrix([-sp.Rational(1, 2), s3/2]),
     sp.Matrix([-1, 0]), sp.Matrix([-sp.Rational(1, 2), -s3/2]), sp.Matrix([sp.Rational(1, 2), -s3/2])]
def cr(u, v): return u[0]*v[1]-u[1]*v[0]
def dist2(X, i, j): return sp.simplify((X[i]-X[j]).dot(X[i]-X[j]))
def lineang(X, a, b, c, d):   # (cross, dot) of AaAb and AcAd, normalised by both lengths: determines the line angle
    u = X[b]-X[a]; v = X[d]-X[c]; n = sp.sqrt(u.dot(u)*v.dot(v))
    return (sp.simplify(cr(u, v)/n), sp.simplify(u.dot(v)/n))
def meas(X, m):
    return dist2(X, m[1], m[2]) if m[0] == 'd' else lineang(X, *m[1:])
designs = [
 ([('d',0,1),('d',0,3),('d',2,4),('d',2,5),('g',0,3,4,5),('g',1,3,2,5)], {2,4,5}),
 ([('d',0,1),('d',0,3),('d',2,5),('d',4,5),('g',0,3,2,5),('g',1,3,2,4)], {2,4,5}),
 ([('d',0,2),('d',0,3),('d',1,4),('d',1,5),('g',0,3,1,4),('g',2,3,4,5)], {1,4,5}),
]
for des, mov in designs:
    X = [H[k] + (sp.Matrix([t, 0]) if k in mov else sp.zeros(2, 1)) for k in range(6)]
    same = all(sp.simplify(sp.Matrix(list(meas(X, m)) if m[0]=='g' else [meas(X, m)]) -
                           sp.Matrix(list(meas(H, m)) if m[0]=='g' else [meas(H, m)])) == sp.zeros(2 if m[0]=='g' else 1, 1) for m in des)
    # non-congruent for t != 0: some squared distance is a nonconstant function of t
    nonc = [(i, j, sp.expand(dist2(X, i, j))) for i in range(6) for j in range(i+1, 6) if sp.expand(dist2(X, i, j) - dist2(H, i, j)) != 0]
    print(des, 'moved', sorted(mov), 'all six measurements constant in t:', same, '| e.g.', nonc[0])
