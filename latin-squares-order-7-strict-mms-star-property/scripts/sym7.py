# Random Latin squares of order 7 invariant under a random paratopism of small order; feeds gen7.add
import random, itertools, sys, time, json
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import gen7
from gen7 import add, n
def rand_perm_order(p):
  # random permutation of order dividing p with random cycle type
  k=random.randint(0,n//p); pts=list(range(n)); random.shuffle(pts)
  perm=list(range(n))
  for c in range(k):
    cyc=pts[c*p:(c+1)*p]
    for i in range(p): perm[cyc[i]]=cyc[(i+1)%p]
  return perm
def act(s,t):
  a,b,c,pi=s; u=(t[pi[0]],t[pi[1]],t[pi[2]])
  return (a[u[0]],b[u[1]],c[u[2]])
def search(s,maxnodes=20000):
  rc={}; rs={}; cs={}; nodes=[0]
  def orbit(t):
    o=[t]; x=act(s,t)
    while x!=t:
      o.append(x); x=act(s,x)
      if len(o)>50: return None
    return o
  def place(o):
    done=[]
    for (r,c,v) in set(o):
      if (r,c) in rc or (r,v) in rs or (c,v) in cs:
        for d in done: undo(d)
        return None
      rc[(r,c)]=v; rs[(r,v)]=c; cs[(c,v)]=r; done.append((r,c,v))
    return done
  def undo(t):
    r,c,v=t; del rc[(r,c)]; del rs[(r,v)]; del cs[(c,v)]
  def dfs():
    nodes[0]+=1
    if nodes[0]>maxnodes: return False
    if len(rc)==n*n: return True
    # choose empty cell with fewest options
    best=None
    for r in range(n):
      for c in range(n):
        if (r,c) in rc: continue
        opts=[v for v in range(n) if (r,v) not in rs and (c,v) not in cs]
        if best is None or len(opts)<len(best[2]): best=(r,c,opts)
    r,c,opts=best; random.shuffle(opts)
    for v in opts:
      o=orbit((r,c,v))
      if o is None: continue
      d=place(o)
      if d is None: continue
      if dfs(): return True
      for t in d: undo(t)
    return False
  if dfs(): return [[rc[(r,c)] for c in range(n)] for r in range(n)]
  return None
if __name__=="__main__":
  random.seed(int(sys.argv[1])); prev=json.load(open(sys.argv[2]))
  for L in prev['reps']: gen7.add(L,'prev')
  t0=time.time()
  while gen7.mass<gen7.TOTAL and time.time()-t0<float(sys.argv[3]):
    p=random.choice([2,3,5,7,2,3,2,3,6,4])
    pi=random.choice(list(itertools.permutations(range(3))) if random.random()<0.5 else [(0,1,2)])
    s=(rand_perm_order(p),rand_perm_order(p),rand_perm_order(p),pi)
    L=search(s)
    if L: gen7.add(L,f'sym p={p} pi={pi}')
  print("classes",len(gen7.reps),"missing",gen7.TOTAL-gen7.mass)
  json.dump({'reps':gen7.reps,'auts':gen7.auts},open('reps7.json','w'))
