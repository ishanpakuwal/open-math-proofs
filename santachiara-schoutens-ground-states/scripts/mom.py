import sys, numpy as np
from m import configs, Qup, nup, ndn, permsign
from coh import makeX
from sol import load, solve2
def T(state,L):
    new=[((c[0]+1)%L,c[1],c[2]) for c in state]
    par=[c[1] for c in new]
    order=sorted(range(len(new)),key=lambda j:new[j][0])
    return tuple(new[j] for j in order), permsign(par,order)
def check(L,X):
    bad=0
    for s in configs(L):
        if sum(c[1] for c in s)>L-2: continue
        a={}
        for t,v in Qup(s,L,X).items():
            t2,sg=T(t,L); a[t2]=a.get(t2,0)+sg*v
        s2,sg=T(s,L); b={}
        for t,v in Qup(s2,L,X).items(): b[t]=b.get(t,0)+sg*v
        if any(a.get(k,0)!=b.get(k,0) for k in set(a)|set(b)): bad+=1
    return bad
U,A,b=load(10); x,K=solve2(A,b)
for L in range(4,10):
    print(L,check(L,makeX(x,U)),check(L,makeX((x+K[0])%2,U)))
