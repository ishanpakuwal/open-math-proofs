import random,sys
from fractions import Fraction as F
exec(open('b.py').read().split("m=int(sys.argv[1])")[0])
def itin(x,N):
    w=[]
    for _ in range(N):
        assert x!=F(1,2)
        w.append(0 if x<F(1,2) else 1); x=T(x)
    return w
def runs_ok(w,m):
    run=None
    for i in range(1,len(w)):
        if w[i]==1: run=0
        elif run is not None:
            run+=1
            if run>m-3: return False
    return True
def surgery(w,m,pat):
    Bs=tuple([1]+[0]*(m-2))
    # first p>=1 with R followed by >=m-2 L's
    for p in range(1,len(w)-m):
        if w[p]==1 and all(w[p+t]==0 for t in range(1,m-1)):
            break
    else:
        return None  # no bad block in window
    if w[0:p]==w[m-1:p+m-1]:
        if p<=m-2:  # E2a
            if pat[m-1]<pat[0]: return ([0]*(p-1)+[1], Bs,'E2a-rot')
            return ([0]*p+[1]+[0]*(m-3),(1,),'E2a-swap')
        assert p==m-1
        if pat[m-1]>pat[0]: return ([1]+[0]*(m-3)+[1],Bs,'E2b-A')
        return ([1]+[0]*(m-1),(1,),'E2b-B')
    return (w[:p],Bs,'tau2')
random.seed(int(sys.argv[2]))
m=int(sys.argv[1]); stats={}
for trial in range(int(sys.argv[3])):
    q=random.choice([2**40+1,3**25,10**12+39])
    x=F(random.randrange(1,q),q)
    # bias towards near-critical orbits sometimes
    if random.random()<0.5:
        k=random.randrange(1,m+3); c=F(1,2)
        y=F(random.randrange(1,q),q*2**random.randrange(m,3*m))
        x=c+y-F(1,2**(random.randrange(m,3*m)))
        if not (0<x<1) or x==F(1,2): continue
    o=[x]
    for _ in range(m-1): o.append(T(o[-1]))
    if len(set(o))<m: continue
    pat=pattern(x,m)
    w=itin(x,120)
    r=surgery(w,m,pat)
    if r is None:
        stats['none']=stats.get('none',0)+1; continue
    pre,tail,tag=r
    x2=point(tuple(pre),tail)
    ok = pattern(x2,m)==pat and supk(x2)<=F(2**(m-1),2**(m-1)+1)
    stats[(tag,ok)]=stats.get((tag,ok),0)+1
    if not ok: print("FAIL",m,w[:30],pat,tag); break
print(m,stats)
