import sys, itertools, networkx as nx
from networkx.generators.atlas import graph_atlas_g
def lexbfs_all(adj,n):
    # enumerate all LexBFS orderings
    res=[]
    def rec(order,labels):
        if len(order)==n: res.append(tuple(order)); return
        rem=[v for v in range(n) if v not in order]
        best=max(labels[v] for v in rem)
        for v in rem:
            if labels[v]==best:
                nl=dict(labels)
                for u in adj[v]:
                    if u not in order: nl[u]=labels[u]+(n-len(order),)
                rec(order+[v],nl)
    rec([],{v:() for v in range(n)})
    return res
def lexplus(adj,n,sig):
    pos={v:i for i,v in enumerate(sig)}
    order=[];labels={v:() for v in range(n)}
    for k in range(n):
        rem=[v for v in range(n) if v not in order]
        best=max(labels[v] for v in rem)
        v=max((u for u in rem if labels[u]==best),key=lambda u:pos[u])
        order.append(v)
        for u in adj[v]:
            if u not in order: labels[u]=labels[u]+(n-k,)
    return tuple(order)
def cycles(G):
    n=G.number_of_nodes(); adj={v:set(G[v]) for v in G}
    L=lexbfs_all(adj,n); f={s:lexplus(adj,n,s) for s in L}
    lens=set(); seen=set()
    for s in L:
        path=[];x=s;idx={}
        while x not in idx and x not in seen:
            idx[x]=len(path);path.append(x);x=f[x]
        if x in idx: lens.add(len(path)-idx[x])
        seen.update(path)
    return lens
mx=int(sys.argv[1])
for G in graph_atlas_g()[1:]:
    if G.number_of_nodes()>mx: break
    pass
    c=cycles(G)
    if len(c)>1: print(G.number_of_nodes(),sorted(G.edges()),sorted(c)); sys.stdout.flush()
print("done")
