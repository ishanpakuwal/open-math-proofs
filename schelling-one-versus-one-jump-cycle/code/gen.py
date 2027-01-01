import networkx as nx
from fractions import Fraction as F
E4=[(0,3),(0,4),(0,6),(0,7),(1,3),(1,5),(1,6),(1,8),(2,4),(2,5),(2,7),(2,8),(3,6),(3,7),(4,6),(4,8),(5,7),(5,8)]
def build(D):
    s=D-4
    G=nx.Graph(); G.add_edges_from(E4)
    typ={0:2,7:2,1:1,3:1,4:0,8:0}
    nxt=9
    for (p,q,t) in [(8,6,1),(3,5,2),(0,2,0)]:
        for _ in range(s):
            G.add_edge(nxt,p); G.add_edge(nxt,q); typ[nxt]=t; nxt+=1
    # Konig: double until regular
    while True:
        de={v:D-G.degree(v) for v in G}
        assert min(de.values())>=0
        if max(de.values())==0: break
        n=G.number_of_nodes(); H=nx.Graph(); H.add_edges_from(G.edges()); H.add_nodes_from(G.nodes())
        H.add_edges_from((u+n,v+n) for u,v in G.edges()); H.add_nodes_from(v+n for v in G)
        H.add_edges_from((v,v+n) for v in G if de[v]>0)
        G=H
    return G,typ
moves=[(3,5),(8,6),(0,2),(5,3),(6,8),(2,0)]
def ratio(G,pl,v,t):
    c=[0,0,0]
    for u in G[v]:
        if u in pl: c[pl[u]]+=1
    own=c[t]; mo=max(c[j] for j in range(3) if j!=t)
    return None if own+mo==0 else F(own,own+mo)
for D in range(4,11):
    G,typ=build(D); pl=dict(typ); res=[]
    assert all(G.degree(v)==D for v in G)
    for (u,w) in moves:
        t=pl[u]; assert w not in pl
        rb=ratio(G,pl,u,t); del pl[u]; pl[w]=t; ra=ratio(G,pl,w,t); res.append((rb,ra))
    print(D,G.number_of_nodes(),pl==typ,set(res), "works for tau >", max(r[0] for r in res), "open range up to", F(2,D))
