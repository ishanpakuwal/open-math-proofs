"""Numerical checks (no part of the proof).
1. Cavity equations (46), (50) on the 'ladder' networks of the counterexample.
2. Uncorrelated networks: Eq. (46) in distribution by population dynamics, giant component."""
import numpy as np
def ladder(n):
    st={0:[1,-1],1:[1,-1,2,-2,3,-3]}
    nb={(a,x):[(a,(x+d)%n) for d in st[a]]+[(1-a,x)] for a in (0,1) for x in range(n)}
    m={(i,j):0.0 for i in nb for j in nb[i]}
    for _ in range(400):
        m={(i,j):1/(len(nb[i])-sum(m[l,i] for l in nb[i] if l!=j)) for (i,j) in m}
    B=sum(len(nb[j])-sum(m[i,j] for i in nb[j]) for j in nb)/sum(map(len,nb.values()))
    k=sum(map(len,nb.values()))/len(nb); return k,B,(k-2)/(k-1)
for n in (7,8,20,50): print("ladder n=%d: <k>=%.3f B=%.6f bound=%.6f"%((n,)+ladder(n)))
rng=np.random.default_rng(5)
def cm(ks,ps,N=300000,T=120):
    ks=np.array(ks);ps=np.array(ps,float);ps/=ps.sum();kb=(ks*ps).sum();q=ks*ps/kb
    r=np.zeros(N)
    for _ in range(T):
        k=rng.choice(ks,N,p=q);s=np.zeros(N)
        for j in range(ks.max()-1):
            a=j<k-1; s[a]+=1-r[rng.integers(0,N,a.sum())]
        r=1/(1+s)
    u=(r>1-1e-9).mean(); pf=(ps*u**ks).sum()
    kg=kb*(1-u*u)/(1-pf); return kg,(1-r.mean())/(1-u*u),(kg-2)/(kg-1)
for ks,ps in [([4],[1]),([3,7],[1,1]),([2,3],[1,1]),([1,4],[1,1]),([1,2,8],[2,2,1]),([2,10],[3,1])]:
    print("degrees",ks,"weights",ps,"giant <k>=%.4f B=%.5f bound=%.5f"%cm(ks,ps))
