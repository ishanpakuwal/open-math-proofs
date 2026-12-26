import numpy as np, networkx as nx, math
from itertools import permutations
def broom(G,D):
    n=len(G); R0=[v for v in G if v not in D]
    for a in R0:
        for b in R0:
            if a==b or not G.has_edge(a,b): continue
            P={v for v in D if set(G[v])-D=={a}}; Q={v for v in D if set(G[v])-D=={b}}
            if P|Q==D and len(P)==len(Q) and not any(G.has_edge(p,q) for p in P for q in Q) and all(G.has_edge(r,a) and G.has_edge(r,b) for r in R0 if r not in(a,b)): return True
    return False
eq=tot=0
for G in nx.graph_atlas_g():
    n=len(G)
    if n<2 or not nx.is_connected(G): continue
    ec=nx.eccentricity(G); D={v for v in G if ec[v]>=3}
    if not D: continue
    k=len(D)/2; lam=np.linalg.eigvalsh(np.diag((A:=nx.to_numpy_array(G)).sum(1))-A)[1]
    f=((n-k+1)-math.sqrt((n-k+1)**2-4*(n-2*k)))/2
    tot+=1; e=abs(lam-f)<1e-9; eq+=e
    assert e==broom(G,D),(G.edges,lam,f)
print('graphs with D nonempty:',tot,'equality cases:',eq,'all match')
