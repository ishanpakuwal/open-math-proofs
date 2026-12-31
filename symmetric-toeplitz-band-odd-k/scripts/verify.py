import sys; import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nul import *
def model(n,k):
    m=n+k; r=m%k; s=m%(k+1); q=m//(k+1); eps=(-1)**q
    T=lambda j: ((j-r)%k + s)%(k+1)
    g=lambda jp: -eps*(1 if jp>=s else -1)
    # path from a_k with lam=1
    a=0; j=k; h=0
    while True:
        i=(j-s)%(k+1); b=g(j)*a
        if i==k: cP=b; break
        j=(i+r)%k; a=1-b; h+=1
    seen=set(); 
    j=k
    # collect path a-indices
    pa={k}; jj=k
    while True:
        i=(jj-s)%(k+1)
        if i==k: break
        jj=(i+r)%k; pa.add(jj)
    cyc=[];seen=set(pa)
    for j0 in range(k):
        if j0 in seen: continue
        c=[j0]; seen.add(j0); j=T(j0)
        while j!=j0: c.append(j); seen.add(j); j=T(j)
        cyc.append(c)
    mus=set()
    for c in cyc:
        mu=1
        for j in c: mu*= -g(T(j))
        mus.add(mu)
    assert len(mus)<=1
    N=len(cyc)
    if N and mus=={1}:
        assert len(cyc[0])%2==1
        return N,N,h
    if N: assert (len(cyc[0])%2==0) <= (cP!=0)
    return (1 if cP==0 else 0),N,h
bad=0
for k in range(1,16,2):
    for n in range(1,2*(k*k+k)+1):
        N0m,Nm,h=model(n,k)
        N0=n-rank(S(n,k)); N=n-rank(A(n,k))
        if (N0m,Nm)!=(N0,N): bad+=1; print(k,n,N0m,N0,Nm,N)
print("bad",bad)
