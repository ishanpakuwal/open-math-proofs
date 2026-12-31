import sys; import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from nul import *
def model(n,k):
    m=n+k; r=m%k; s=m%(k+1); q=m//(k+1); eps=(-1)**q
    g=lambda j: -eps if j>=s else eps
    T=lambda j: ((j-r)%k+s)%(k+1)
    # path: backwards from k: a_k=0 -> b_{(k-s)%(k+1)} ... T^{-1}
    Tinv={T(j):j for j in range(k)}
    # cycles of T on {0..k-1} excluding path
    path=[]; x=k
    while x in Tinv: x=Tinv[x]; path.append(x)
    # path values: a_k=0; a_{Tinv(k)}: a_k = g_k (lam - a_{Tinv k}) => a_prev = lam - a_k/g_k
    c=0; cur=k; cs=[]
    while cur in Tinv:
        prev=Tinv[cur]; c = 1 - c*g(cur)  # since 1/g=g
        cs.append(c); cur=prev
    # end: cur has no preimage => cur = (k - ...)? b end condition: b_k=0 relates to a_cur via type I? return c_h
    seen=set(path)|{k}; cyc=[]
    for j in range(k):
        if j in seen: continue
        C=[j]; seen.add(j); y=T(j)
        while y!=j: C.append(y); seen.add(y); y=T(y)
        cyc.append(C)
    mus=[]
    for C in cyc:
        p=1
        for j in C: p*= -g(T(j))
        mus.append(p)
    return dict(r=r,s=s,eps=eps,h=len(path),cs=cs,cyc=cyc,mu=mus)
