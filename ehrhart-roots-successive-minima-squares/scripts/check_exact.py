# Exact check: Ehrhart polynomial (from lattice point counts of tP, t=0..4), successive minima, and both sides of Problem 5.1
# for P = conv(+-v_i). Usage: python3 check_exact.py "[[1,0,0],[0,1,0],[1,1,9]]"
# exact verification for P = conv(±v_i)
import itertools, sys
from fractions import Fraction as F
from scipy.spatial import ConvexHull
import numpy as np, sympy
vs=eval(sys.argv[1]); n=len(vs[0])
V=[tuple(v) for v in vs]+[tuple(-x for x in v) for v in vs]
H=ConvexHull(np.array(V,dtype=float))
# exact facets: for each simplex facet, integer normal via cross product of vertex differences
fac=set()
for s in H.simplices:
    P=[V[i] for i in s]
    M=sympy.Matrix([[P[j][c]-P[0][c] for c in range(n)] for j in range(1,n)])
    a=M.nullspace()[0]; a=a*sympy.ilcm(*[x.q for x in a]); g=sympy.igcd(*[int(x) for x in a]); a=[int(x)//g for x in a]
    b=sum(a[c]*P[0][c] for c in range(n))
    if b<0: a=[-x for x in a]; b=-b
    assert all(sum(a[c]*w[c] for c in range(n))<=b for w in V)
    fac.add((tuple(a),b))
fac=list(fac)
R=max(abs(x) for v in V for x in v)
def cnt(t):
    return sum(1 for p in itertools.product(range(-R*t,R*t+1),repeat=n) if all(sum(a[c]*p[c] for c in range(n))<=b*t for a,b in fac))
vals=[cnt(t) for t in range(0,5)]
s=sympy.symbols('s')
poly=sympy.interpolate(list(zip(range(5),vals)),s)
print("counts",vals,"Ehrhart",sympy.expand(poly))
G=[sympy.Poly(poly,s).coeff_monomial(s**i) for i in range(n+1)]
lhs=(G[n-1]**2-2*G[n]*G[n-2])/G[n]**2
# successive minima exact: gauge(z)=max a.z/b
pts=[p for p in itertools.product(range(-2*R,2*R+1),repeat=n) if any(p)]
g=sorted((max(F(sum(a[c]*p[c] for c in range(n)),b) for a,b in fac),p) for p in pts)
basis=[];lam=[]
for val,p in g:
    if sympy.Matrix(basis+[list(p)]).rank()>len(basis):
        basis.append(list(p)); lam.append(val)
        if len(basis)==n: break
rhs=sum((l/2)**2 for l in lam)
print("lambda",lam,"sum gamma^2",lhs,float(lhs),"sum (lambda/2)^2",rhs,float(rhs), "violated" if lhs>rhs else "ok")
print("roots -gamma:",[complex(r) for r in sympy.Poly(poly,s).nroots()])
