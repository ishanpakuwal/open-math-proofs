import itertools, json, sys
sys.argv=['x','6']
import os; exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'mms.py')).read().split('def minnonneg')[0])
n=6
def triples(L): return [(i,j,L[i][j]) for i in range(n) for j in range(n)]
def conj(T,p): return [tuple(t[p[k]] for k in range(3)) for t in T]
def tosq(T):
  L=[[0]*n for _ in range(n)]
  for a,b,c in T: L[a][b]=c
  return L
def rowcyc(L):
  res=[]
  for a in range(n):
    for b in range(a+1,n):
      perm=[L[b][L[a].index(s)] for s in range(n)]  # map symbol in row a -> symbol in row b same column
      seen=[0]*n; cs=[]
      for s in range(n):
        if not seen[s]:
          k=0;x=s
          while not seen[x]: seen[x]=1;x=perm[x];k+=1
          cs.append(k)
      res.append(tuple(sorted(cs)))
  return tuple(sorted(res))
def ntrans(L):
  cnt=0
  for p in itertools.permutations(range(n)):
    if len({L[i][p[i]] for i in range(n)})==n: cnt+=1
  return cnt
def inv(L):
  T=triples(L)
  rc=tuple(sorted(rowcyc(tosq(conj(T,p))) for p in itertools.permutations(range(3))))
  return (rc,ntrans(L))
cls={}
for L in reduced_squares(n):
  k=inv(L)
  if k not in cls: cls[k]=L
print(len(cls))
json.dump(list(cls.values()),open('reps6.json','w'))
for k,L in cls.items(): print(k[1],L)
