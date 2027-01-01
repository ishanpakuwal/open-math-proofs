import random, itertools, sys
from fractions import Fraction as F
# classes: list of (cat, isred, count); rank[cat][theta]
def make(classes):
    tot=tuple(c[2] for c in classes); red=[c[1] for c in classes]; cat=[c[0] for c in classes]
    K=len(classes)
    def ratio(v): return F(sum(v[k] for k in range(K) if red[k]), sum(v))
    coal=[v for v in itertools.product(*[range(r+1) for r in tot]) if sum(v)>0]
    rat={v:ratio(v) for v in coal}
    def partitions(rem,maxv):
        if sum(rem)==0: yield []; return
        for v in coal:
            if v>maxv or any(a>b for a,b in zip(v,rem)): continue
            nr=tuple(b-a for a,b in zip(v,rem))
            for rest in partitions(nr,v): yield [v]+rest
    def core(rank, find_all=False):
        res=[]
        for P in partitions(tot,tot):
            cur=[[] for _ in range(K)]
            for v in P:
                t=rat[v]
                for k in range(K): cur[k]+=[rank[cat[k]].get(t,10**9)]*v[k]
            blocked=False
            for v in coal:
                t=rat[v]; ok=True
                for k in range(K):
                    if v[k]==0: continue
                    rt=rank[cat[k]].get(t,10**9)
                    if sum(1 for x in cur[k] if rt<x)<v[k]: ok=False;break
                if ok: blocked=True;break
            if not blocked:
                if not find_all: return P
                res.append(P)
        return res if find_all else None
    return core, coal, rat
if __name__=="__main__":
    f=lambda s:[F(x) for x in s.split()]
    # Example 3.1: unlisted ratios worst (rank big), keep order of listed
    X=f("6/7 5/6 4/5 7/9 3/4 7/8 1 5/7"); B1=f("6/7 5/6 4/5 7/9 3/4 7/8 5/7")
    Y=f("5/6 4/5 7/9 3/4 6/7 7/8 1 5/7"); B2=f("3/4 7/9 4/5 5/6 6/7 7/8 5/7"); Z=f("3/4 7/9 4/5 5/6 6/7 7/8 1 5/7")
    # 0 (blue singleton) must be included: blue alone ratio 0. After 5/7 comes "..." ; put 0 right after listed for blues? red alone =1 is listed.
    def rk(lst): 
        d={t:i for i,t in enumerate(lst)}; d.setdefault(F(0),len(lst)); return d
    # categories: 0 X-red,1 b1,2 Y,3 b2,4 Z-red (separate cats, since blue orders differ slightly)
    rank=[rk(X),rk(B1),rk(Y),rk(B2),rk(Z)]
    core,coal,rat=make([(0,1,4),(1,0,1),(2,1,1),(3,0,1),(4,1,2)])
    print("Example 3.1 core:", core(rank))
