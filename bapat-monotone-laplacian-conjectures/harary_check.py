"""Rigorous exact check (rational arithmetic) that the 11-vertex tree with A_ij = 1/d_ij
(the Harary matrix) is a counterexample to Bapat's Conjecture 1 (and, via A' = J - I - A,
i.e. a'_ij = 1 - 1/d_ij, to Conjecture 2).
Method: exact characteristic polynomial (sympy) and root isolation show lambda_2 is simple with
an explicit gap; a rational approximate eigenvector u, orthogonal to 1, has an exactly computed
residual; Davis-Kahan bounds the distance from u to the true eigenvector; the bound is far below
the margins in the sign/monotonicity violations."""
import sympy as sp, networkx as nx, mpmath as mp
from fractions import Fraction as F
edges=[(0,1),(0,7),(0,10),(1,2),(1,5),(1,6),(2,3),(2,4),(7,8),(8,9)]
n=11; T=nx.Graph(edges); d=dict(nx.all_pairs_shortest_path_length(T))
A=[[F(0) if i==j else F(1,d[i][j]) for j in range(n)] for i in range(n)]
L=[[(sum(A[i]) if i==j else -A[i][j]) for j in range(n)] for i in range(n)]
x=sp.symbols('x')
Ls=sp.Matrix(n,n,lambda i,j: sp.Rational(L[i][j].numerator,L[i][j].denominator))
p=sp.Poly(Ls.charpoly(x).as_expr(),x)
assert sp.gcd(p,p.diff(x)).degree()==0, 'repeated eigenvalue'   # all eigenvalues simple
iv=sorted(p.intervals(eps=sp.Rational(1,10**12)),key=lambda r:r[0][0])
(a1,b1),_=iv[1]; (a2,b2),_=iv[2]
print('lambda2 in [%s,%s], lambda3 >= %s'%(float(a1),float(b1),float(a2)))
# approximate eigenvector with mpmath, rationalised, projected onto 1-perp exactly
mp.mp.dps=50
E,Q=mp.eigsy(mp.matrix([[mp.mpf(L[i][j].numerator)/L[i][j].denominator for j in range(n)] for i in range(n)]))
idx=sorted(range(n),key=lambda k:E[k])[1]
u=[F(str(mp.nstr(Q[i,idx],40))) for i in range(n)]
m=sum(u)/n; u=[ui-m for ui in u]
nu2=sum(ui*ui for ui in u)
Lu=[sum(L[i][j]*u[j] for j in range(n)) for i in range(n)]
th=sum(u[i]*Lu[i] for i in range(n))/nu2
r2=sum((Lu[i]-th*u[i])**2 for i in range(n))
# theta lies near lambda2; distance from theta to rest of spectrum (on 1-perp) >= delta
th_f=float(th); assert float(a1)-1e-6<th_f<float(b1)+1e-6
delta=min(F(th)-F(0) , F(a2.p,a2.q)-F(th))      # eigenvalue 0 excluded anyway (u is orthogonal to 1)
delta=F(a2.p,a2.q)-F(th) if True else delta
assert delta>0
# Davis-Kahan: sin(angle) <= ||r||/delta. Use bound on squares: sin^2 <= r2/(delta^2 nu2)
s2=r2/(delta*delta*nu2)
print('sin^2(angle) <=',float(s2))
# so the unit eigenvector f (sign chosen) satisfies |f_i - u_i/|u|| <= sqrt(2 - 2cos) <= sqrt(2 s2) roughly; use eps:
eps=2*float(s2)**0.5+1e-30
un=[float(ui)/float(nu2)**0.5 for ui in u]
print('component error bound',eps)
print('u (normalised):',[round(v,6) for v in un])
neg=[i for i in range(n) if un[i]<-eps]; pos=[i for i in range(n) if un[i]>eps]
assert len(neg)+len(pos)==n, 'a component is too close to 0'
print('negative vertices',neg,'positive',pos)
print('sign-change edges',[e for e in edges if (e[0] in neg)!=(e[1] in neg)])
# The only sign-change edge is {0,1}, no zero entries, so only Case (i) with characteristic edge {0,1}
# could hold; it needs |f| to increase along the path 0 -> 10 (leaf at 0).  It decreases:
assert (0 in pos)==(10 in pos)
gap=abs(un[0])-abs(un[10]); assert gap>2*eps
print('|f0| - |f10| = %.6f > 0 (error bound %.1e): monotonicity fails on edge 0-10. COUNTEREXAMPLE VERIFIED'%(gap,eps))
