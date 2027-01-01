# count set partitions of [n] fixed by a permutation: brute force via restricted growth for small n
import sys
def partitions(n):
    def rec(i,a,m):
        if i==n: yield tuple(a); return
        for b in range(m+1):
            a.append(b); yield from rec(i+1,a,max(m,b+1)); a.pop()
    yield from rec(0,[],0)
def canon(blocks):
    return frozenset(frozenset(b) for b in blocks)
for n in range(1,12):
    R=[(i+1)%n for i in range(n)]; C=[n-1-i for i in range(n)]
    parts=[]
    for a in partitions(n):
        bl={}
        for i,b in enumerate(a): bl.setdefault(b,[]).append(i)
        parts.append(canon(bl.values()))
    S=set(parts)
    app=lambda p,P: frozenset(frozenset(p[x] for x in b) for b in P)
    fixC=sum(1 for P in parts if app(C,P)==P)
    # rotation classes
    seen=set(); cls=[]
    for P in parts:
        if P in seen: continue
        orb=set(); Q=P
        for _ in range(n): orb.add(Q); Q=app(R,Q)
        seen|=orb; cls.append(orb)
    sc=sum(1 for o in cls if app(C,next(iter(o))) in o)
    # vertex reflection: i -> -i mod n
    V=[(-i)%n for i in range(n)]
    fixV=sum(1 for P in parts if app(V,P)==P)
    print(n,'SC partitions',fixC,'SC rotation classes',sc,'fix vertex-refl',fixV,flush=True)
