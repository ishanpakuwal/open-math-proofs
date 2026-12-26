import sys
from itertools import permutations
from collections import defaultdict
def clusterpoly(u,L):
    n=len(u); res=[]
    # sequences of starts 0=e1<...<ek, gaps in [1,n-1], total length e_k+n<=L
    out=defaultdict(lambda: defaultdict(int))
    def rec(starts,req):
        ln=starts[-1]+n
        out[ln][sum(req)]+= (-1)**len(starts)
        for g in range(1,n):
            e=starts[-1]+g
            if e+n>L: break
            r=req+[0]*(e+n-len(req))
            for j in range(n):
                if u[j]>r[e+j]: r[e+j]=u[j]
            rec(starts+[e],r)
    rec([0],list(u))
    return tuple(tuple(sorted((k,v) for k,v in out[l].items() if v)) for l in range(n,L+1))
def plus(u):
    n=len(u);pos={x:i for i,x in enumerate(u)}
    return tuple(tuple(sorted(abs(pos[i]-pos[j]) for j in range(i+1,n+1))) for i in range(1,n))
n=int(sys.argv[1]); L=int(sys.argv[2])
W=defaultdict(list); C={}
for p in permutations(range(1,n+1)):
    W[clusterpoly(p,L)].append(p); C[p]=plus(p)
bad=0
for k,cls in W.items():
    cs=set(C[p] for p in cls)
    if len(cs)>1:
        bad+=1
        if bad<=5: print("Wilf(trunc) class spans cross classes:",[''.join(map(str,p)) for p in cls])
cross=defaultdict(list)
for p,c in C.items(): cross[c].append(p)
inv={p:k for k,cls in W.items() for p in cls}
split=sum(1 for c,cls in cross.items() if len(set(inv[p] for p in cls))>1)
print("n",n,"L",L,"Wilf classes",len(W),"cross classes",len(cross),"cross classes split by Wilf",split,"wilf spanning",bad)
for c,cls in cross.items():
    if len(set(inv[p] for p in cls))>1:
        print("example split cross class:",[''.join(map(str,p)) for p in cls]); break
