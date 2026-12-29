# site-ordered simple convention: sign (-1)^{#occupied sites < p}, amplitude 1, no wrap corrections
import sys
from m import configs, amp, nup, ndn
from x1 import X1
ONE={k:(lambda n,m:1) for k in X1}
def Qs(state,L):
    occ={}
    for c in state:
        for k in range(c[1]): occ[(c[0]+k)%L]=c
    res={}
    for i in range(L):
        if i in occ: continue
        C1=occ.get((i-1)%L); C2=occ.get((i+1)%L)
        co,sp=amp(C1,C2,ONE)
        if co==0: continue
        sg=(-1)**sum(1 for j in occ if j<i)
        size=1+(C1[1] if C1 else 0)+(C2[1] if C2 else 0)
        start=C1[0] if C1 else i
        E=(start,size,sp if size%2 else 0)
        new=[c for c in state if c not in (C1,C2)]+[E]
        ns=tuple(sorted(new))
        res[ns]=res.get(ns,0)+sg
    return res
def nil(L):
    bad=0
    for st in configs(L):
        if sum(c[1] for c in st)>L-3: continue
        r2={}
        for s,v in Qs(st,L).items():
            for t,w in Qs(s,L).items(): r2[t]=r2.get(t,0)+v*w
        if any(r2.values()): bad+=1
    return bad
for L in range(3,10): print(L,nil(L))
