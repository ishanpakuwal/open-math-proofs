# Numerical illustration for Bamberg-Glasby-Harper-Praeger Question 5:
# f(n,m) = rho(n,m) (n/m)^(1 - phi(m)/m), rho = proportion of permutations of S_n with order coprime to m.
# Recurrence: n rho(n) = sum_{1<=k<=n, gcd(k,m)=1} rho(n-k)  (from C'(x)/C(x) = sum_{gcd(k,m)=1} x^(k-1)).
import numpy as np, sys
from math import gcd
N=int(sys.argv[1]) if len(sys.argv)>1 else 30000
for m in (6,10,14,15,21,30):
    th=sum(1 for k in range(1,m+1) if gcd(k,m)==1)/m
    mask=np.array([1.0 if gcd(k,m)==1 else 0.0 for k in range(N+1)])
    r=np.zeros(N+1); r[0]=1.0
    for n in range(1,N+1): r[n]=np.dot(mask[1:n+1], r[n-1::-1][:n])/n
    n=np.arange(N+1); f=np.where(n>0, r*np.where(n>0,(n/m),1.0)**(1-th),0)
    worst=0
    for b in range(m):
        seq=f[(b if b>0 else m)::m]
        d=np.sign(np.diff(seq)); ch=np.nonzero(d[1:]!=d[:-1])[0]
        last=int((ch[-1]+2)*m+b) if len(ch) else 0
        worst=max(worst,last)
    print(f"m={m}: every residue class is monotone from n = {worst} up to n = {N}; f({N}) = {f[N]:.6f}")
