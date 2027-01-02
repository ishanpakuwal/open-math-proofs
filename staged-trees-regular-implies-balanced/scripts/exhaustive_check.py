import itertools, sys
from collections import Counter
# tree: nested tuples; leaf = None; internal = tuple of children
def trees(n):  # binary/ternary trees with n internal nodes
    if n==0: yield None; return
    for k in (2,3):
        for split in comps(n-1,k):
            for ch in itertools.product(*[list(trees(m)) for m in split]):
                yield tuple(ch)
def comps(n,k):
    if k==1: yield (n,); return
    for a in range(n+1):
        for r in comps(n-a,k-1): yield (a,)+r
def internals(t,path=()):
    if t is None: return []
    out=[(path,t)]
    for j,c in enumerate(t): out+=internals(c,path+(j,))
    return out
def partitions(lst):
    if not lst: yield []; return
    f=lst[0]
    for p in partitions(lst[1:]):
        for i in range(len(p)):
            yield p[:i]+[[f]+p[i]]+p[i+1:]
        yield [[f]]+p
def poly(t,path,st):  # interpolating polynomial: Counter of frozenset-multiset monomials
    if t is None: return Counter({():1})
    s=st[path]; res=Counter()
    for j,c in enumerate(t):
        for m,co in poly(c,path+(j,),st).items():
            res[tuple(sorted(m+((s,j),)))]+=co
    return res
def down(t,path,st):
    m=()
    while t is not None:
        j=len(t)-1; m+=((st[path],j),); path=path+(j,); t=t[j]
    return tuple(sorted(m))
def mul(a,b):
    r=Counter()
    for m1,c1 in a.items():
        for m2,c2 in b.items(): r[tuple(sorted(m1+m2))]+=c1*c2
    return r
def sub(t,path):
    for j in path: t=t[j]
    return t
N=int(sys.argv[1]); found=0
for t in trees(N):
    ints=internals(t)
    for part in partitions(list(range(len(ints)))):
        if all(len(b)==1 for b in part): continue
        if any(len({len(ints[i][1]) for i in b})>1 for b in part): continue
        st={}
        for si,b in enumerate(part):
            for i in b: st[ints[i][0]]=si
        reg=True; bal=True
        for b in part:
            for x,y in itertools.combinations(b,2):
                pi,ti=ints[x]; ps,ts=ints[y]; k=len(ti)-1
                for j in range(k):
                    D=lambda p,tt,jj: down(tt[jj],p+(jj,),st)
                    if tuple(sorted(D(pi,ti,j)+D(ps,ts,k)))!=tuple(sorted(D(ps,ts,j)+D(pi,ti,k))): reg=False
                    P=lambda p,tt,jj: poly(tt[jj],p+(jj,),st)
                    if +mul(P(pi,ti,j),P(ps,ts,k))!=+mul(P(ps,ts,j),P(pi,ti,k)): bal=False
        if reg and not bal:
            found+=1
            if found<=5: print('COUNTER',t,part)
print(N,'found',found)
