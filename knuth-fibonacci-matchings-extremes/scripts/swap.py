from functools import lru_cache
def N(S,n):
    dp={(0,0,0):1}
    for i in range(1,n+1):
        nd={}
        for (a,b,c),v in dp.items():
            if i not in S:
                k=(b,c,0); nd[k]=nd.get(k,0)+v; continue
            for d,used in ((-1,a),(0,b),(1,c)):
                slot=i+d
                if slot<1 or slot>n or used: continue
                t=[a,b,c]; t[d+1]=1; k=(t[1],t[2],0); nd[k]=nd.get(k,0)+v
        dp=nd
    return sum(dp.values())
def tree(p,n):
    S=set(); t=N(frozenset(),n)
    for v in p: S.add(v); t+=N(frozenset(S),n)
    return t
for m in range(2,9):
    n=3*m
    p=list(range(2,n+1,3))+list(range(3,n+1,3))+list(range(1,n+1,3))
    base=tree(p,n); best=(0,None)
    S=set()
    for k in range(n-1):
        S.add(p[k])
        alt=(S-{p[k]})|{p[k+1]}
        g=N(frozenset(alt),n)-N(frozenset(S),n)
        if g>best[0]: best=(g,k+1)
    print(m,n,base,best)
