import random, networkx as nx, sys
from pre import pre
rng=random.Random(7); mp=0; bad=0
for it in range(20000):
    n=rng.randint(3,25); T=nx.Graph(); T.add_nodes_from(range(n))
    for v in range(1,n):
        if rng.random()<0.85: T.add_edge(v,rng.randint(0,v-1))
    adj={v:list(T[v]) for v in T}; s=list(range(n)); rng.shuffle(s)
    p,c=pre(adj,n,s)
    if c!=2 or p>mp: mp=max(mp,p); print(n,nx.number_connected_components(T),p,c)
