import numpy as np, itertools, sys
from fractions import Fraction as F
import sympy as sp
V=3
X=list(itertools.product([0,1],repeat=V))
def lab(s): return frozenset(int(c)-1 for c in s)
P=[(lab(a),lab(b)) for a,b in [('1','1'),('2','23'),('3','123'),('12','12'),('13','13'),('23','23'),('123','123')]]
q=sp.symbols('q0:8',positive=True)
def lam(L,M):
    Ml=sorted(M); pm={}
    for x,qq in zip(X,q):
        k=tuple(x[i] for i in Ml); pm[k]=pm.get(k,0)+qq
    return sum(sp.Rational(1,2**len(M))*(-1)**sum(k[Ml.index(i)] for i in L)*sp.log(v) for k,v in pm.items())
lams=[lam(L,M) for L,M in P]
# homogeneous degree-0 in q (lambda invariant under scaling q), so use q as unnormalised weights; Jacobian wrt q0..q6 with q7 = 1 fixed (chart)
J=sp.Matrix([[sp.diff(l,qi) for qi in q[:7]] for l in lams]).subs(q[7],1)
Jf=sp.lambdify(q[:7],J,'numpy')
rng=np.random.default_rng(0)
vals=[]
for t in range(4000):
    a=rng.choice([0.1,0.5,1,3]); p=rng.dirichlet(np.full(8,a)); p=p/p[7]
    d=np.linalg.det(np.array(Jf(*p[:7]),float)); vals.append((d,p))
pos=[v for v in vals if v[0]>0]; neg=[v for v in vals if v[0]<0]
print(len(pos),len(neg))
# pick moderately-conditioned witnesses, round to rationals, exact det
def exact(p):
    r=[sp.Rational(int(round(x*1000)),1000) for x in p[:7]]
    return sp.Matrix(J.subs(dict(zip(q[:7],r)))).det(), r
for grp in (pos,neg):
    grp.sort(key=lambda v:-abs(v[0])*min(v[1])/max(v[1]))
    d,r=exact(grp[0][1]); print(float(d), r)
print('---')
from fractions import Fraction
def exact2(p):
    r=[sp.Rational(Fraction(float(x)).limit_denominator(10**6)) for x in p[:7]]
    return sp.Matrix(J.subs(dict(zip(q[:7],r)))).det(), r
for grp in (pos,neg):
    grp.sort(key=lambda v:-min(v[1][:7])/max(v[1][:7].max(),1))
    for v in grp[:3]:
        d,r=exact2(v[1]); print(sp.sign(d), float(d), [float(x) for x in r])
