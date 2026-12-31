import random, networkx as nx, sys
import os; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','scripts-trees'))
from pre import pre
rng=random.Random(int(sys.argv[2]))
mp=0;mc=0
for it in range(int(sys.argv[1])):
    k=rng.randint(2,9); m=rng.randint(2,12); n=k+m
    G=nx.Graph(); G.add_nodes_from(range(n))
    for i in range(k):
        for j in range(i+1,k): G.add_edge(i,j)
    mode=rng.random()
    for i in range(k,n):
        if mode<0.5:
            d=rng.randint(1,k); nb=rng.sample(range(k),d)
        else:
            p=rng.random(); nb=[j for j in range(k) if rng.random()<p]
        for j in nb: G.add_edge(i,j)
    if not nx.is_connected(G): continue
    adj={v:list(G[v]) for v in G}
    s=list(range(n)); rng.shuffle(s)
    p,c=pre(adj,n,s)
    if c>mc or p>mp:
        mc=max(mc,c); mp=max(mp,p); print(n,k,'pre',p,'cyc',c, sorted(G.edges()) if c>2 else ''); sys.stdout.flush()
print('done',mp,mc)
