import random, sys, networkx as nx
from fractions import Fraction as F
def run(seed,n,d,k,tau,steps,emp):
    R=random.Random(seed)
    G=nx.random_regular_graph(d,n,seed=seed); adj=[list(G[v]) for v in range(n)]
    pl=[R.randrange(k) for _ in range(n)]
    for v in R.sample(range(n),emp): pl[v]=-1
    def cost(pl,v,t):
        cnt=[0]*k
        for u in adj[v]:
            if pl[u]>=0 and u!=v: cnt[pl[u]]+=1
        own=cnt[t]; mo=max(cnt[j] for j in range(k) if j!=t)
        if own+mo==0 and sum(cnt)==0: return tau
        if own+mo==0: return tau  # neighbours exist? cannot happen
        return max(F(0),tau-F(own,own+mo))
    seen={}
    for it in range(steps):
        key=tuple(pl)
        if key in seen: return (seed,n,d,k,it-seen[key],G,key)
        seen[key]=it
        cand=[]
        for a in range(n):
            if pl[a]<0: continue
            t=pl[a]; c0=cost(pl,a,t)
            if c0==0: continue
            for b in range(n):
                if pl[b]!=-1: continue
                pl[a]=-1; pl[b]=t
                if cost(pl,b,t)<c0: cand.append((a,b))
                pl[a]=t; pl[b]=-1
        if not cand: return None
        a,b=R.choice(cand); pl[b]=pl[a]; pl[a]=-1
    return None
d=int(sys.argv[1]); N=int(sys.argv[2])
tau=F(2,d)-F(1,1000)
for seed in range(N):
    R0=random.Random(seed)
    n=R0.choice([x for x in range(d+2,19) if (x*d)%2==0])
    k=R0.choice([3,3,4]); emp=R0.randint(1,max(1,n//3))
    r=run(seed,n,d,k,tau,3000,emp)
    if r: print("CYCLE",r[:5],nx.to_graph6_bytes(r[5],header=False).decode().strip(),r[6]); sys.stdout.flush(); break
print("done")
