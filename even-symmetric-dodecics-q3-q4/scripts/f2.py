import sympy as sp, itertools, cvxpy as cp, numpy as np
from collections import defaultdict
X=sp.symbols('x0:3')
F=3*sum(x**6 for x in X)-2*sum(X[i]**4*X[j]**2 for i in range(3) for j in range(3) if i!=j)+3*X[0]**2*X[1]**2*X[2]**2
coef=dict(sp.Poly(sp.expand(F),*X).terms())
mons=[e for e in itertools.product(range(4),repeat=3) if sum(e)==3]
expr=defaultdict(lambda:0); G=cp.Variable((len(mons),len(mons)),symmetric=True); t=cp.Variable()
for i,a in enumerate(mons):
  for j,b in enumerate(mons): expr[tuple(p+q for p,q in zip(a,b))]+=G[i,j]
cons=[G-t*np.eye(len(mons))>>0]+[expr[e]==float(coef.get(e,0)) for e in expr]
cp.Problem(cp.Maximize(t),cons).solve(solver='CLARABEL'); print(t.value)
keys=sorted({tuple(sorted(e)) for e in itertools.product(range(0,7,2),repeat=3) if sum(e)==6})
idx={k:i for i,k in enumerate(keys)}; y=cp.Variable(len(keys)); eps=cp.Variable(); cons=[]
cls=defaultdict(list)
for e in mons: cls[tuple(a%2 for a in e)].append(e)
for c,L in cls.items():
  m=len(L); Mm=cp.bmat([[y[idx[tuple(sorted(p+q for p,q in zip(L[i],L[j])))]] for j in range(m)] for i in range(m)]); cons.append(Mm-eps*np.eye(m)>>0)
cons+=[sum(float(v)*y[idx[tuple(sorted(e))]] for e,v in coef.items())==-1, eps<=1]
p=cp.Problem(cp.Maximize(eps),cons); p.solve(solver='CLARABEL'); print(p.status, eps.value)
