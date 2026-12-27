import sys
from functools import lru_cache
def divide(p,a):
    p=p[:]; 
    if len(p)<a: return None
    out=[0]*(len(p)-a+1)
    for k in range(len(out)-1,-1,-1):
        c=p[k+a-1]; out[k]=c
        for t in range(a): p[k+t]-=c
    return out if all(x==0 for x in p) else None
@lru_cache(None)
def qf(p):
    p=list(p)
    if p==[1]: return True
    for a in range(len(p),1,-1):
        r=divide(p,a)
        if r is not None and qf(tuple(r)): return True
    return False
def nicepeo(n,nb):
    @lru_cache(None)
    def ok(S):
        if len(S)<=1: return True
        for v in S:
            N=nb[v]&S
            if all(b in nb[a] for a in N for b in N if a<b) and (all(u<v for u in N) or all(u>v for u in N)):
                if ok(S-{v}): return True
        return False
    return ok(frozenset(range(n)))
for fn in sys.argv[1:]:
    mm=[]; cnt=0; fac=0
    for line in open(fn):
        w,c=line.split(':'); c=tuple(int(x) for x in c.split())
        n=len(w); p=[int(x) for x in w]
        nb=[set() for _ in range(n)]
        for i in range(n):
            for j in range(i+1,n):
                if p[i]>p[j]: nb[i].add(j); nb[j].add(i)
        f=qf(c); g=nicepeo(n,nb); cnt+=1; fac+=f
        if f!=g: mm.append((w,c,f,g))
    print(fn,cnt,"factor",fac,"mismatch",len(mm),mm[:5])
