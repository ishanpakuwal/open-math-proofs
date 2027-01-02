import itertools,sys
from collections import Counter
def Qtable(l,k):
  M=l**k; sq=Counter((a*a)%M for a in range(M))
  # number of (b,c) with bc = r mod M
  bc=Counter((b*c)%M for b in range(M) for c in range(M))
  return [sum(sq[s]*bc[(d-s)%M] for s in sq) for d in range(M)]
def leg(e,l): return 1 if pow(e,(l-1)//2,l)==1 else -1
for l in []:
  for k in [1,2,3]:
    if l**k>400: continue
    Q=Qtable(l,k); M=l**k; res={}
    for d in range(M):
      if d==0: key=('zero',)
      else:
        j=0; e=d
        while e%l==0: e//=l; j+=1
        key=(j,leg(e,l))
      res.setdefault(key,set()).add(Q[d])
    print(l,k,{kk:sorted(v) for kk,v in sorted(res.items(),key=str)})
print("----")
from fractions import Fraction as Fr
for l,k in [(3,4),(3,5),(5,4)]:
  Q=Qtable(l,k); M=l**k; res={}
  for d in range(M):
    if d==0: key=('zero',)
    else:
      j=0; e=d
      while e%l==0: e//=l; j+=1
      key=(j,leg(e,l))
    res.setdefault(key,set()).add(Fr(Q[d],M*M))
  print(l,k,{kk:[str(x) for x in v] for kk,v in sorted(res.items(),key=str)})
