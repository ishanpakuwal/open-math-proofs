# Search-guided certificate builder: python3 cert7b.py reps.json lo hi out.json
import json, sys, time, numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
n=7
reps=json.load(open(sys.argv[1])); reps=reps['reps'] if isinstance(reps,dict) else reps
lo,hi=int(sys.argv[2]),int(sys.argv[3]); rng=np.random.default_rng(1)
def exact(cols,S):
  P=3*n; m=len(S)
  A=[[Fr(1 if p in cols[c] else 0) for c in S]+[Fr(1)] for p in range(P)]
  piv=[]; r=0
  for c in range(m):
    pr=next((i for i in range(r,P) if A[i][c]!=0),None)
    if pr is None: continue
    A[r],A[pr]=A[pr],A[r]; inv=1/A[r][c]; A[r]=[x*inv for x in A[r]]
    for i in range(P):
      if i!=r and A[i][c]!=0:
        f=A[i][c]; A[i]=[x-f*y for x,y in zip(A[i],A[r])]
    piv.append(c); r+=1
  assert all(A[i][m]==0 for i in range(r,P))
  lam={S[piv[k]]:A[k][m] for k in range(r)}   # free vars = 0
  lam={c:v for c,v in lam.items() if v!=0}
  if any(v<0 for v in lam.values()): return None
  for p in range(P):
    if sum(v for c,v in lam.items() if p in cols[c])!=1: return None
  return lam
def fracmatch(cols,forbid):
  P=3*n; C=len(cols); A=np.zeros((P,C))
  for c,t in enumerate(cols):
    for p in t: A[p,c]=1
  for attempt in range(5):
    res=linprog(rng.random(C)+0.1,A_eq=A,b_eq=np.ones(P),bounds=[(0,0) if c in forbid else (0,None) for c in range(C)],method='highs-ds')
    if res.status!=0: return None
    S=[c for c in range(C) if res.x[c]>1e-9]
    lam=exact(cols,S)
    if lam: return lam
  raise Exception("exact solve failed")
def find_bad(masks,stars):
  # generator over non-star hitting sets; masks may grow between yields (sound: a larger family
  # has fewer hitting sets, and branching on a support unhit at that time stays exhaustive)
  def rec(T,k,forb):
    best=None
    for s in masks:
      if s & T == 0:
        a=s & ~forb
        if best is None or bin(a).count('1')<bin(best).count('1'):
          best=a
          if a==0: break
    if best is None:
      if T not in stars: yield T
      return
    if k==0 or best==0: return
    f=forb
    while best:
      c=best & -best; best^=c
      yield from rec(T|c,k-1,f)
      f|=c
  yield from rec(0,n,0)
out=[]
for L in reps[lo:hi]:
  t0=time.time()
  cols=[(i,n+j,2*n+L[i][j]) for i in range(n) for j in range(n)]
  stars={sum(1<<c for c in range(n*n) if p in cols[c]) for p in range(3*n)}
  fam=[fracmatch(cols,set()) for _ in range(20)]
  status='ok'
  masks=[sum(1<<c for c in l) for l in fam]
  for T in find_bad(masks,stars):
    if any(m & T == 0 for m in masks): continue
    Tc={c for c in range(n*n) if T>>c&1}
    lam=fracmatch(cols,Tc)
    if lam is None: status='FAIL'; print("FAIL",L,sorted(Tc),flush=True); break
    fam.append(lam); masks.append(sum(1<<c for c in lam))
  print(status,len(fam),'matchings',f'{time.time()-t0:.1f}s',flush=True)
  out.append({'square':L,'status':status,'matchings':[{str(c):str(v) for c,v in l.items()} for l in fam]})
  json.dump(out,open(sys.argv[4],'w'))
