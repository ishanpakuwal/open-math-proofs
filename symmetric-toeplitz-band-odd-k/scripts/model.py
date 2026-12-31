import sys; import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from nul import *
from fractions import Fraction
def graph(n,k):
    m=n+k; r=m%k; s=m%(k+1); q=m//(k+1); eps=(-1)**q
    # vertices ('a',j),('b',j) j in 0..k ; type1 edges a_j - b_{(j-r)%k} j<k ; type2 a_j - b_{(j-s)%(k+1)} sign
    adj={}
    def add(u,v,t,sg):
        adj.setdefault(u,[]).append((v,t,sg)); adj.setdefault(v,[]).append((u,t,sg))
    for j in range(k): add(('a',j),('b',(j-r)%k),1,1)
    for j in range(k+1):
        sg = 1 if j>=s else -1
        add(('a',j),('b',(j-s)%(k+1)),2,-eps*sg)   # a_j = (-eps*sg) * b
    return adj
def cycles(n,k):
    adj=graph(n,k); seen=set(); cyc=[]
    # path from ('a',k)
    path=[('a',k)]; seen.add(('a',k)); cur=('a',k); prev=None
    while True:
        nxt=[x for x in adj[cur] if x[0] not in seen]
        if not nxt: break
        cur=nxt[0][0]; seen.add(cur); path.append(cur)
    for v in adj:
        if v in seen: continue
        c=[v]; seen.add(v); cur=v
        while True:
            nxt=[x for x in adj[cur] if x[0] not in seen]
            if not nxt: break
            cur=nxt[0][0]; seen.add(cur); c.append(cur)
        cyc.append(c)
    return path,cyc,adj
def signprod(c,adj):
    p=1
    L=len(c)
    for i in range(L):
        u,v=c[i],c[(i+1)%L]
        for (w,t,sg) in adj[u]:
            if w==v and t==2: p*=sg
    return p
if __name__=="__main__":
    bad=0
    for k in [3,5,7,9,11]:
        for n in range(1,2*(k*k+k)+1):
            N0=n-rank(S(n,k)); N=n-rank(A(n,k))
            path,cyc,adj=cycles(n,k)
            sp=[signprod(c,adj) for c in cyc]
            # type2 sign product: a_j=g*b => along cycle composite multiplier = prod(-g)?? record
            plus=sum(1 for x in sp if x==(1 if True else 0))
            if len(cyc)!=N or not(N0-sum(1 for x in sp if x==1) in (0,1) or N0-sum(1 for x in sp if x==-1) in (0,1)):
                bad+=1; print("bad",k,n,N0,N,len(cyc),sp)
            if k==7 and n<40: print(k,n,"N0",N0,"N",N,"cyc",len(cyc),"signs",sp,"lens",[len(c)//2 for c in cyc])
    print("bad",bad)
