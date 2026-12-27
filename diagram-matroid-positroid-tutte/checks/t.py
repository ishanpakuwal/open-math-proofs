import itertools,sys
from collections import Counter
def ranks(cols,n):
    m=len(cols)
    # rank of each subset via max matching (Kuhn)
    def mm(X):
        match={}  # row->col
        def aug(c,seen):
            av=cols[c]
            for r in range(n):
                if av>>r&1 and r not in seen:
                    seen.add(r)
                    if r not in match or aug(match[r],seen):
                        match[r]=c; return True
            return False
        k=0
        for c in X:
            if aug(c,set()): k+=1
        return k
    T=Counter()
    for X in range(1<<m):
        cs=[c for c in range(m) if X>>c&1]
        r=mm(cs); T[(n-r,len(cs)-r)]+=1
    return frozenset(T.items())
def run(n,allmasks):
    bad=0
    for w in itertools.permutations(range(n)):
        B=[sum(1<<p for p in range(n) if w[p]<=w[k]) for k in range(n)]
        R=[sum(1<<p for p in range(k,n)) for k in range(n)]
        masks=range(1<<n) if allmasks else [0,(1<<n)-1]
        vals=set()
        for mask in masks:
            cols=[]
            for k in range(n):
                if mask>>k&1: cols+=[B[k]&R[k],B[k]|R[k]]
                else: cols+=[B[k],R[k]]
            vals.add(ranks(cols,n))
        # also DM_w itself (E(w)): columns U_k and {k}
        cols=[]
        for k in range(n): cols+=[1<<k, B[k]|R[k]]
        vals.add(ranks(cols,n))
        if len(vals)>1:
            bad+=1
            if bad<=3: print("diff",w,len(vals))
    print(n,"bad",bad)
n=int(sys.argv[1]); run(n,sys.argv[2]=="all")
