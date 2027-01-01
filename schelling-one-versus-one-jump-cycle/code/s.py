import sys, itertools, networkx as nx
from fractions import Fraction as F
sys.setrecursionlimit(100000)
def g6(s): return nx.from_graph6_bytes(s.encode())
def ratio(G,pl,v,k):
    t=pl[v]; cnt=[0]*k
    for u in G[v]: cnt[pl[u]]+=1
    own=cnt[t]; mo=max(cnt[j] for j in range(k) if j!=t)
    return F(own,own+mo) if own+mo>0 else None
def improving(G,pl,k,tau,mode):
    n=len(pl); out=[]
    if mode=='swap':
        base=[ratio(G,pl,v,k) for v in range(n)]
        for a in range(n):
            if base[a]>=tau: continue
            for b in range(a+1,n):
                if pl[a]==pl[b] or base[b]>=tau: continue
                q=list(pl); q[a],q[b]=q[b],q[a]
                if ratio(G,q,b,k)>base[a] and ratio(G,q,a,k)>base[b]: out.append(tuple(q))
    return out
def has_cycle(G,k,counts,tau,mode):
    n=G.number_of_nodes()
    seq=[]
    for t,c in enumerate(counts): seq+= [t]*c
    states=set(itertools.permutations(seq))
    succ={s:improving(G,s,k,tau,mode) for s in states}
    D=nx.DiGraph(); D.add_nodes_from(states)
    for s,l in succ.items():
        for t in l: D.add_edge(s,t)
    try:
        c=nx.find_cycle(D); return c
    except nx.NetworkXNoCycle: return None
if __name__=='__main__':
    k=int(sys.argv[1]); counts=tuple(map(int,sys.argv[2].split(','))); tau=F(sys.argv[3])
    for line in sys.stdin:
        G=g6(line.strip())
        c=has_cycle(G,k,counts,tau,'swap')
        if c: print(line.strip(), counts, tau, len(c), c[:3]); sys.stdout.flush()
