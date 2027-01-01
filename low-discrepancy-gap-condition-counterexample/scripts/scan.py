import itertools, sys
from fractions import Fraction as F
from gap import feasible
Q=int(sys.argv[1]); K=int(sys.argv[2])
cnt=0
for k in range(3,K+1):
  for q in range(k,Q+1):
    for parts in itertools.combinations_with_replacement(range(1,q),k):
      if sum(parts)!=q: continue
      pi=[F(p,q) for p in parts]
      from math import gcd
      if gcd(*parts)!=1: continue
      r=feasible(pi); cnt+=1
      if r is None or not r[0]: print('INFEASIBLE/UNKNOWN',parts,q,r,flush=True)
print('checked',cnt)
