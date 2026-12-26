"""Checks Theorem B: for k>=4 and M>=k-2 with gcd(M+1,k-2)=1, the cyclic permutation
sigma(i) = (M+1) i mod n, n=(k-1)M+1, has every cyclic k-window order-isomorphic to a value shift
of pi_k = 1 3 4 ... k 2, the window set is exactly T_k (k patterns), and T_k is not a rotation class."""
from math import gcd
def std(s):
    r=sorted(s); return tuple(r.index(x)+1 for x in s)
def T(k):
    pi=(1,)+tuple(range(3,k+1))+(2,)
    return {tuple((x-1+s)%k+1 for x in pi) for s in range(k)}
def is_rotation_class(S,k):
    return any(S=={p[i:]+p[:i] for i in range(k)} for p in S)
bad=0; cases=0
for k in range(4,13):
    Tk=T(k); assert len(Tk)==k and not is_rotation_class(Tk,k)
    for M in range(k-2,k-2+40):
        if gcd(M+1,k-2)!=1: continue
        n=(k-1)*M+1; sig=[(M+1)*i%n for i in range(n)]
        assert sorted(sig)==list(range(n))
        W={std([sig[(j+t)%n] for t in range(k)]) for j in range(n)}
        cases+=1
        if W!=Tk: bad+=1; print("FAIL",k,M)
print("cases",cases,"failures",bad)
