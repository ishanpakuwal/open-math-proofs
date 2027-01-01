# Brute force: cover enumerator of H_alpha(231), alpha=(t,1,...,1), vs sum C(n-t,k)C(n+t,k)x^k
from collections import Counter
from math import comb
from lst import elems
for n in range(1,7):
    for t in range(0,n+1):
        d=Counter(c for w,c in elems(n,t))
        pred={k:comb(n-t,k)*comb(n+t,k) for k in range(n-t+1)}
        print(n,t,'ok' if dict(d)==pred else ('FAIL',dict(d),pred))
