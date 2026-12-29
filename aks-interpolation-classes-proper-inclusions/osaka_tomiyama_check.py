import numpy as np
from scipy.optimize import linprog
U=np.concatenate([[0.0],np.geomspace(1e-6,1e6,3000)])
def gen(u,x): return x/(u+x) if u>0 else np.ones_like(x)
def inC(fv,lam):
    A=np.array([gen(u,lam) for u in U]).T; A=np.hstack([A,lam[:,None]])
    r=linprog(np.zeros(A.shape[1]),A_eq=A,b_eq=fv,bounds=[(0,None)]*A.shape[1],method='highs')
    return r.status==0
def g(n,x): return sum(x**(2*k+1)/(2*k+1) for k in range(n))
rng=np.random.default_rng(1)
for n in [2,3]:
  for al in [0.9,0.5,0.2]:
    F=lambda y: g(n,al*y/(1+y))
    res=[inC(F(lam),lam) for lam in [np.sort(np.exp(rng.uniform(-4,4,2*n))) for _ in range(300)]]
    print(n,al,"interpolable",sum(res),"/300")
