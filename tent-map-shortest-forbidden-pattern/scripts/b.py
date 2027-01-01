import sys, itertools
from fractions import Fraction as F
# tent T(x)=2min(x,1-x); point from itinerary: prefix word (0=L,1=R) + periodic tail
def point(prefix, tail):
    # fixed point of tail composition: inverse branches L: y->y/2, R: y->1-y/2
    # x = f_tail(x) : affine a x + b
    a,b=F(1),F(0)
    for s in reversed(tail):
        # x = g_s(x'), compose: current map M(x)=a x+b maps tail-suffix value; new = g_s(M)
        if s==0: a,b=a/2,b/2
        else: a,b=-a/2,1-b/2
    xt = b/(1-a)
    x=xt
    for s in reversed(prefix):
        x = x/2 if s==0 else 1-x/2
    return x
def T(x): return 2*min(x,1-x)
def pattern(x,m):
    o=[x]
    for _ in range(m-1): o.append(T(o[-1]))
    if len(set(o))<m: return None
    s=sorted(o); return tuple(s.index(v)+1 for v in o)
def supk(x,K=200):
    best=0
    for _ in range(K):
        x=T(x); best=max(best,x)
    return best
m=int(sys.argv[1]); L=int(sys.argv[2])
allp=set()
for n in range(m, m+L):
    for w in itertools.product((0,1),repeat=n):
        for tail in ((1,),(0,1),(1,1,0)):
            p=pattern(point(w,tail),m)
            if p: allp.add(p)
def okblocks(w):
    # positions>=1: after any R, at most m-3 L's before next R (prefix must end with R or run<=m-3 then tail starts R)
    run=None
    for i in range(1,len(w)):
        if w[i]==1:
            run=0
        else:
            if run is not None:
                run+=1
                if run>m-3: return False
    return True
good=set()
tails=[(1,),tuple([1]+[0]*(m-2))]+[tuple([1]+[0]*b) for b in range(1,m-2)]
for n in range(m, m+L):
    for w in itertools.product((0,1),repeat=n):
        if not okblocks(w): continue
        for tail in tails:
            p=pattern(point(w,tail),m)
            if p: good.add(p)
print(m,len(allp),len(good),sorted(allp-good))
