import numpy as np, itertools, sys
from scipy.optimize import milp, LinearConstraint, Bounds
n=int(sys.argv[1])
def reduced_squares(n):
  sq=[[None]*n for _ in range(n)]
  for j in range(n): sq[0][j]=j
  for i in range(n): sq[i][0]=i
  def rec(pos):
    if pos==n*n: yield [r[:] for r in sq]; return
    i,j=divmod(pos,n)
    if sq[i][j] is not None and (i==0 or j==0): yield from rec(pos+1); return
    for s in range(n):
      if all(sq[i][k]!=s for k in range(j)) and all(sq[k][j]!=s for k in range(i)):
        sq[i][j]=s; yield from rec(pos+1); sq[i][j]=None
  yield from rec(n+1)
def minnonneg(L):
  cols=[(i,n+j,2*n+L[i][j]) for i in range(n) for j in range(n)]
  P=3*n; C=len(cols)
  # vars: w (P, free in [-B,B]), y (C binary)
  B=1000
  A=[];lb=[];ub=[]
  for c,(a,b,d) in enumerate(cols):
    row=np.zeros(P+C); row[a]=row[b]=row[d]=1; row[P+c]=-3*B-1
    A.append(row); lb.append(-np.inf); ub.append(-1)
  row=np.zeros(P+C); row[:P]=1; A.append(row); lb.append(0); ub.append(0)
  cst=np.r_[np.zeros(P),np.ones(C)]
  res=milp(cst,constraints=LinearConstraint(np.array(A),lb,ub),integrality=np.r_[np.zeros(P),np.ones(C)],bounds=Bounds(np.r_[-B*np.ones(P),np.zeros(C)],np.r_[B*np.ones(P),np.ones(C)]))
  return round(res.fun), res.x
best=99;cnt=0
for L in reduced_squares(n):
  cnt+=1
  m,x=minnonneg(L)
  if m<best or m<n:
    best=min(best,m); print(cnt,m,L,flush=True)
    if m<n: print("COUNTEREXAMPLE w=",np.round(x[:3*n],3)); break
print("done",cnt,best)
