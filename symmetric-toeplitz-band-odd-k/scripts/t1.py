import sys; import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nul import *
from math import gcd
def phi(q): return sum(1 for a in range(1,q+1) if gcd(a,q)==1)
for k in [1,3,5,7,9]:
    T=2*(k*k+k); W={}; bad65=[]; W01=0; c62=0
    for n in range(1,T+1):
        N0=n-rank(S(n,k)) if n>0 else 0
        N=n-rank(A(n,k))
        W[N0]=W.get(N0,0)+1
        if N0 not in (N,0,1) or (N0>1 and N0!=N) or (N0==1 and (n%2==0 or N0>N)): bad65.append((n,N0,N))
        if N0==1:
            B=kerbasis(S(n,k)); v=B[0]
            if all((v[i]-v[n-1-i])%P==0 for i in range(n)): W01+=1
                # symmetric
            else:
                # check skew; equality claim
                sk=all((v[i]+v[n-1-i])%P==0 for i in range(n))
                if sk and N0!=N: bad65.append(('skew',n,N0,N))
    for n in range(0,k*k+k):
        def sing(m): return m>0 and m-rank(S(m,k))>0
        if sing(n) and sing(n+k*k+k): c62+=1
    W[1]=W.get(1,0)
    pred1=W01+sum(phi(q) for q in range(1,k+1,2))+sum(phi(q) for q in range(1,k//2+1,2))
    predz={z:sum(phi(q) for q in range(1,k//z+1,2))+sum(phi(q) for q in range(1,k//(z+1)+1,2)) for z in range(2,k+2)}
    print(k,"W",dict(sorted(W.items())),"W01",W01,"c62",c62,"pred1",pred1,"predz",{z:v for z,v in predz.items() if v},"bad65",bad65[:5])
