import numpy as np, random, sys
from scipy.optimize import milp, LinearConstraint, Bounds
n=7
def rand_latin(n,rng):
  while True:
    sq=[[None]*n for _ in range(n)]
    ok=True
    def rec(pos):
      if pos==n*n: return True
      i,j=divmod(pos,n)
      cand=[s for s in range(n) if all(sq[i][k]!=s for k in range(j)) and all(sq[k][j]!=s for k in range(i))]
      rng.shuffle(cand)
      for s in cand:
        sq[i][j]=s
        if rec(pos+1): return True
      sq[i][j]=None
      return False
    if rec(0): return sq
def solve(L,strict=True):
  cols=[(i,n+j,2*n+L[i][j]) for i in range(n) for j in range(n)]
  P=3*n; C=len(cols); B=1000
  A=[];lb=[];ub=[]
  for c,(a,b,d) in enumerate(cols):
    row=np.zeros(P+C); row[a]=row[b]=row[d]=1; row[P+c]=-3*B-1
    A.append(row); lb.append(-np.inf); ub.append(-1)
  row=np.zeros(P+C); row[:P]=1; A.append(row); lb.append(0); ub.append(0)
  if strict:
    for p in range(P):
      row=np.zeros(P+C); const=0
      for c,col in enumerate(cols):
        if p in col: row[P+c]=-1; const+=1
        else: row[P+c]=1
      # sum_{c in star}(1-y_c) + sum_{c notin star} y_c >= 1  ->  row.y >= 1-const
      A.append(row); lb.append(1-const); ub.append(np.inf)
  cst=np.r_[np.zeros(P),np.ones(C)]
  res=milp(cst,constraints=LinearConstraint(np.array(A),lb,ub),integrality=np.r_[np.zeros(P),np.ones(C)],bounds=Bounds(np.r_[-B*np.ones(P),np.zeros(C)],np.r_[B*np.ones(P),np.ones(C)]))
  return round(res.fun),res.x
if __name__=="__main__":
  rng=random.Random(int(sys.argv[1])); T=int(sys.argv[2])
  best=99
  # cyclic square first
  sqs=[[[ (i+j)%n for j in range(n)] for i in range(n)]]
  for t in range(T):
    L=sqs[t] if t<len(sqs) else rand_latin(n,rng)
    m,x=solve(L)
    if m<best: best=m; print(t,m,L,flush=True)
    if m<=7: print("CE",t,m,L,list(np.round(x[:3*n],4)),flush=True)
  print("done",best,flush=True)
