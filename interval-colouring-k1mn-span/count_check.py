import itertools
from math import gcd
from collections import Counter
def sols(m,n):
    T=m+n+1; out=[]
    for A in itertools.combinations_with_replacement(range(1,m+2),m):
        for B in itertools.combinations_with_replacement(range(1,n+2),n):
            if A.count(m+1)<1 or A.count(m+1)!=B.count(n+1): continue
            eps={}
            ok=True
            for c in range(1,T+1):
                d=sum(1 for s in A if s<=c<=s+n)-sum(1 for s in B if s<=c<=s+m)
                if c<=m+n:
                    if d not in(1,-1): ok=False;break
                    eps[c]=d
                elif d!=0: ok=False;break
            if ok: out.append((A,B,''.join('+' if eps[c]>0 else '-' for c in range(1,m+n+1))))
    return out

# For every coprime m<n (m<=5, n<=10): all start multisets meeting the counting
# conditions with S(w)=[1,m+n] and at least one top vertex; print the set of k values.
for m in range(1,6):
  for n in range(m+1,11):
    if gcd(m+1,n+1)!=1: continue
    ks=set(A.count(m+1) for A,B,e in sols(m,n))
    print(m,n,sorted(ks))
