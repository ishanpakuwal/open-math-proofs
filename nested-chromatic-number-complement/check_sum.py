import sys, networkx as nx
def chiN(G):
    V=list(G.nodes()); N={v:frozenset(G[v]) for v in V}
    B=nx.DiGraph(); 
    less=lambda u,v: (not G.has_edge(u,v)) and u!=v and (N[u]<N[v] or (N[u]==N[v] and u<v))
    H=nx.Graph(); H.add_nodes_from([('L',v) for v in V]+[('R',v) for v in V])
    for u in V:
        for v in V:
            if less(u,v): H.add_edge(('L',u),('R',v))
    M=nx.bipartite.maximum_matching(H,top_nodes=[('L',v) for v in V])
    return len(V)-len(M)//2
best={}
for line in sys.stdin:
    G=nx.from_graph6_bytes(line.strip().encode()); n=G.number_of_nodes()
    s=chiN(G)+chiN(nx.complement(G))
    if s<n: print("CEX",line.strip(),s,n); sys.stdout.flush()
    best[n]=min(best.get(n,99),s-n)
print(best)
