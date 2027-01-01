import sys, itertools, networkx as nx
from fractions import Fraction as F
def cost(adj,pl,v,t,k,tau):
    cnt=[0]*k
    for u in adj[v]:
        if pl[u]>=0: cnt[pl[u]]+=1
    own=cnt[t]; mo=max(cnt[j] for j in range(k) if j!=t)
    if own+mo==0: return tau
    return max(F(0),tau-F(own,own+mo))
def succ(adj,pl,k,tau):
    pl=list(pl); out=[]
    for a in range(len(pl)):
        if pl[a]<0: continue
        t=pl[a]; c0=cost(adj,pl,a,t,k,tau)
        if c0==0: continue
        for b in range(len(pl)):
            if pl[b]!=-1: continue
            pl[a]=-1; pl[b]=t
            if cost(adj,pl,b,t,k,tau)<c0: out.append(tuple(pl))
            pl[a]=t; pl[b]=-1
    return out
k=int(sys.argv[1]); counts=tuple(map(int,sys.argv[2].split(','))); tau=F(sys.argv[3])
for line in sys.stdin:
    G=nx.from_graph6_bytes(line.strip().encode()); n=G.number_of_nodes(); adj=[list(G[v]) for v in range(n)]
    seq=[]
    for t,c in enumerate(counts): seq+=[t]*c
    seq+=[-1]*(n-len(seq))
    D=nx.DiGraph()
    for s in set(itertools.permutations(seq)):
        for t in succ(adj,s,k,tau): D.add_edge(s,t)
    try:
        c=nx.find_cycle(D); print(line.strip(),counts,tau,len(c)); sys.stdout.flush()
    except nx.NetworkXNoCycle: pass
