import random, sys, networkx as nx
from fractions import Fraction as F
def run(seed,n,d,k,tau,steps):
    R=random.Random(seed)
    G=nx.random_regular_graph(d,n,seed=seed); adj=[list(G[v]) for v in range(n)]
    pl=[R.randrange(k) for _ in range(n)]
    def rat(pl,v):
        cnt=[0]*k
        for u in adj[v]: cnt[pl[u]]+=1
        t=pl[v]; own=cnt[t]; mo=max(cnt[j] for j in range(k) if j!=t)
        return F(own,own+mo) if own+mo else F(0)
    seen={}
    hist=[]
    for it in range(steps):
        key=tuple(pl)
        if key in seen: return (seed,n,d,k,it-seen[key],G,hist[seen[key]:],key)
        seen[key]=it
        base=[rat(pl,v) for v in range(n)]
        cand=[]
        for a in range(n):
            if base[a]>=tau: continue
            for b in range(a+1,n):
                if pl[a]==pl[b] or base[b]>=tau: continue
                pl[a],pl[b]=pl[b],pl[a]
                if rat(pl,b)>base[a] and rat(pl,a)>base[b]: cand.append((a,b))
                pl[a],pl[b]=pl[b],pl[a]
        if not cand: return None
        a,b=R.choice(cand); hist.append((a,b)); pl[a],pl[b]=pl[b],pl[a]
    return None
d=int(sys.argv[1]); tau=F(sys.argv[2]); N=int(sys.argv[3])
for seed in range(N):
    n=random.Random(seed).choice([x for x in range(d+2,17) if (x*d)%2==0])
    k=random.Random(seed+7).choice([3,3,4,5])
    r=run(seed,n,d,k,tau,3000)
    if r:
        print("CYCLE",r[:5],nx.to_graph6_bytes(r[5],header=False).decode().strip(),r[6],r[7]); sys.stdout.flush(); break
print("done")
