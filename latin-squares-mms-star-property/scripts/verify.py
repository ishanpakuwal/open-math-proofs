# Independent exact checker: python3 verify.py cert.json n k
import json, sys, itertools
from fractions import Fraction as Fr
import numpy as np
cert=json.load(open(sys.argv[1])); n=int(sys.argv[2]); k=int(sys.argv[3])
for entry in cert:
  L=entry['square']
  assert sorted(map(sorted,L))==[list(range(n))]*n and all(sorted(L[i][j] for i in range(n))==list(range(n)) for j in range(n))
  cols=[(i,n+j,2*n+L[i][j]) for i in range(n) for j in range(n)]
  masks=[]
  for m in entry['matchings']:
    lam={int(c):Fr(v) for c,v in m.items()}
    assert all(v>0 for v in lam.values())
    for p in range(3*n): assert sum(v for c,v in lam.items() if p in cols[c])==1
    masks.append(sum(1<<c for c in lam))
  M=np.array(masks,dtype=np.uint64)
  for T in itertools.combinations(range(n*n),k):
    t=np.uint64(sum(1<<c for c in T))
    assert ((M & t)==0).any(), (L,T)
  print("ok",len(masks),"matchings",flush=True)
print("ALL OK")
