# Independent exact checker for the usual strict star property of order n:
#   python3 verify7.py cert.json n
# Checks each square is Latin, each matching is an exact fractional perfect matching with positive
# weights, and (by an exhaustive branching search) that every set of at most n cells meeting the
# support of every matching is a star (a row, a column or a symbol class).
import json, sys
from fractions import Fraction as Fr
sys.setrecursionlimit(10000)
cert=json.load(open(sys.argv[1])); n=int(sys.argv[2])
if isinstance(cert,dict): cert=cert['cert']
tot=0
for entry in cert:
  L=entry['square']
  assert all(sorted(r)==list(range(n)) for r in L) and all(sorted(L[i][j] for i in range(n))==list(range(n)) for j in range(n))
  cols=[(i,n+j,2*n+L[i][j]) for i in range(n) for j in range(n)]
  masks=[]
  for m in entry['matchings']:
    lam={int(c):Fr(v) for c,v in m.items()}
    assert all(v>0 for v in lam.values())
    for p in range(3*n): assert sum(v for c,v in lam.items() if p in cols[c])==1
    masks.append(sum(1<<c for c in lam))
  stars={sum(1<<c for c in range(n*n) if p in cols[c]) for p in range(3*n)}
  masks.sort(key=lambda s: bin(s).count('1'))
  nodes=[0]
  def rec(T,k,forb):
    nodes[0]+=1
    best=None
    for s in masks:
      if s & T == 0:
        a=s & ~forb
        if best is None or bin(a).count('1')<bin(best).count('1'):
          best=a
          if a==0: break
    if best is None:                      # T meets every support
      assert T in stars, ("non-star hitting set", L, T)
      return
    if k==0 or best==0: return
    f=forb
    while best:
      c=best & -best; best^=c
      rec(T|c,k-1,f); f|=c
  rec(0,n,0)
  tot+=nodes[0]
  print("ok",len(masks),"matchings, search nodes",nodes[0],flush=True)
print("ALL OK, total nodes",tot)
