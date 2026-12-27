import sys, networkx as nx
for line in sys.stdin:
    G=nx.from_graph6_bytes(line.strip().encode())
    if nx.node_connectivity(G)<3: continue
    ok=True
    for e in list(G.edges()):
        H=G.copy();H.remove_edge(*e)
        if nx.node_connectivity(H)>=3: ok=False;break
    if not ok: continue
    E=list(G.edges())
    print(G.number_of_nodes(),len(E),' '.join(f"{u} {v}" for u,v in E), '#', line.strip())
