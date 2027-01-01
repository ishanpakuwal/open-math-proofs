import random, itertools, sys
from fractions import Fraction as F
from functools import lru_cache
# classes: 0=(cat0,red),1=(cat0,blue),2=(cat1,red),3=(cat1,blue)
def ratio(v): return F(v[0]+v[2], sum(v))
def sp_order(thetas, peak):
    L=[t for t in thetas if t<peak][::-1]; R=[t for t in thetas if t>peak]
    out=[peak] if peak in thetas else []
    i=j=0
    while i<len(L) or j<len(R):
        if j>=len(R) or (i<len(L) and random.random()<0.5): out.append(L[i]); i+=1
        else: out.append(R[j]); j+=1
    return out
def partitions(tot):
    # multiset partitions of vector tot into nonzero vectors, canonical (nonincreasing order)
    tot=tuple(tot)
    def rec(rem, maxv):
        if sum(rem)==0: yield []; return
        # first coalition must contain lowest-index class present? use nonincreasing lex order
        for v in itertools.product(*[range(r+1) for r in rem]):
            if sum(v)==0 or v>maxv: continue
            nr=tuple(a-b for a,b in zip(rem,v))
            for rest in rec(nr, v): yield [v]+rest
    yield from rec(tot, tot)
def core_empty(tot, rank):  # rank[cat][theta] smaller=better
    cat=[0,0,1,1]
    coal=[v for v in itertools.product(*[range(r+1) for r in tot]) if sum(v)>0]
    cr=[(v,ratio(v)) for v in coal]
    for P in partitions(tot):
        # current ratios per class: list
        cur=[[] for _ in range(4)]
        for v in P:
            t=ratio(v)
            for k in range(4): cur[k]+= [rank[cat[k]][t]]*v[k]
        blocked=False
        for v,t in cr:
            ok=True
            for k in range(4):
                if v[k]==0: continue
                rt=rank[cat[k]][t]
                if sum(1 for x in cur[k] if rt<x) < v[k]: ok=False; break
            if ok: blocked=True; break
        if not blocked: return False, P
    return True, None
if __name__=="__main__":
    random.seed(int(sys.argv[1])); N=int(sys.argv[2]); trials=int(sys.argv[3])
    for tr in range(trials):
        while True:
            tot=[random.randint(0,N) for _ in range(4)]
            if 3<=sum(tot)<=N and tot[0]+tot[2]>0 and tot[1]+tot[3]>0: break
        n=sum(tot); R=tot[0]+tot[2]
        thetas=sorted(set(F(r,s) for s in range(1,n+1) for r in range(0,min(R,s)+1) if s-r<=n-R))
        rank=[]
        for c in range(2):
            o=sp_order(thetas, random.choice(thetas)); rank.append({t:i for i,t in enumerate(o)})
        e,P=core_empty(tot,rank)
        if e:
            print("EMPTY", tot, [[str(t) for t in sorted(rank[c],key=rank[c].get)] for c in range(2)]); sys.stdout.flush()
    print("done")
