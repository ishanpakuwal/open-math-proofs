import sys
from fam import graph, lexplus, rot
from tlib import sigma0
def orders(k):
    n,adj=graph(k); S=[sigma0(k)]
    for r in range(4): S.append(lexplus(n,adj,S[-1]))
    return n,adj,S
def ren(k1,c,v):  # vertex at k1=k+1 -> k, v index != c
    cl,i=divmod(v,k1); return cl*(k1-1)+(i if i<c else i-1)
def sepF(adj,tau,pos,a,b):
    for t in range(pos[a]):
        d=tau[t]
        if (d in adj[a])!=(d in adj[b]): return d
    return None
if __name__!="__main__": raise SystemExit
k=int(sys.argv[1]); k1=k+1
n,adj,S=orders(k); n1,adj1,S1=orders(k1)
CR=range(8,k1-13)
bad=0
for r in range(4):
    sig1,tau1=S1[r],S1[r+1]; pos1={v:t for t,v in enumerate(tau1)}
    sig,tau=S[r],S[r+1]; pos={v:t for t,v in enumerate(tau)}
    for x in range(n1):
        for u in range(n1):
            if pos1[x]>=pos1[u]: continue
            F1=sepF(adj1,tau1,pos1,x,u)
            good=False
            for c in CR:
                if x%k1==c or u%k1==c: continue
                if F1 is not None and F1%k1==c: continue
                # deleted
                rx,ru=ren(k1,c,x),ren(k1,c,u)
                F=sepF(adj,tau,pos,rx,ru)
                if (F is None)!=(F1 is None): continue
                if F is not None and F!=ren(k1,c,F1): continue
                if F is not None and ((F in adj[rx])!=(F1 in adj1[x])): continue
                if F is None and ((sig.index(ru)<sig.index(rx))!=(sig1.index(u)<sig1.index(x))): continue
                good=True;break
            if not good: bad+=1
print(k,'pairs at k+1 with no good c:',bad)
