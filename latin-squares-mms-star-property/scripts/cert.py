import json, numpy as np, random, sys
from fractions import Fraction as Fr
from scipy.optimize import milp, linprog, LinearConstraint, Bounds
import sympy
n=int(sys.argv[1]); K=int(sys.argv[2])   # need: no K-set hits all supports (K=n-1)
reps=json.load(open(sys.argv[3]))
rng=np.random.default_rng(1)
def lines(L): return [(i,n+j,2*n+L[i][j]) for i in range(n) for j in range(n)]
def fracmatch(cols,forbid):
  P=3*n; C=len(cols)
  A=np.zeros((P,C))
  for c,t in enumerate(cols):
    for p in t: A[p,c]=1
  ub=[(0,0) if c in forbid else (0,None) for c in range(C)]
  res=linprog(rng.random(C)+0.1,A_eq=A,b_eq=np.ones(P),bounds=ub,method='highs-ds')
  if res.status!=0: return None
  S=[c for c in range(C) if res.x[c]>1e-9]
  # exact solve on support
  M=sympy.Matrix([[1 if p in cols[c] else 0 for c in S] for p in range(P)])
  sol,params=M.gauss_jordan_solve(sympy.ones(P,1))
  sol=sol.subs({q:0 for q in params})
  lam={S[k]:Fr(int(sympy.fraction(sol[k])[0]),int(sympy.fraction(sol[k])[1])) for k in range(len(S))}
  assert all(v>=0 for v in lam.values())
  lam={c:v for c,v in lam.items() if v>0}
  for p in range(P): assert sum(v for c,v in lam.items() if p in cols[c])==1
  return lam
def hitting(C,fam):
  A=np.zeros((len(fam),C))
  for i,lam in enumerate(fam):
    for c in lam: A[i,c]=1
  res=milp(np.ones(C),constraints=LinearConstraint(A,np.ones(len(fam)),np.inf),integrality=np.ones(C),bounds=Bounds(0,1))
  return round(res.fun),[c for c in range(C) if res.x[c]>0.5]
out=[]
for L in reps:
  cols=lines(L); C=len(cols)
  fam=[fracmatch(cols,set())]
  while True:
    h,T=hitting(C,fam)
    if h>K: break
    lam=fracmatch(cols,set(T))
    if lam is None: print("FAIL: T",T,"blocks all for",L); sys.exit(1)
    fam.append(lam)
  print(len(fam),'matchings, hitting number',h,'max support',max(len(l) for l in fam),flush=True)
  out.append({'square':L,'matchings':[{str(c):str(v) for c,v in lam.items()} for lam in fam]})
json.dump(out,open(sys.argv[4],'w'))
