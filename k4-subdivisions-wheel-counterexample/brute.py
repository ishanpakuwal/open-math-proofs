import sys, networkx as nx, itertools
K4=nx.complete_graph(4)
def isK4sub(H):
    H=nx.Graph(H)
    H.remove_nodes_from([v for v in list(H) if H.degree(v)==0])
    if not nx.is_connected(H): return False
    if sorted(set(d for _,d in H.degree()))not in ([2,3],[3]): return False
    # smooth degree 2 vertices
    M=nx.MultiGraph(H)
    for v in [v for v in H if H.degree(v)==2]:
        nb=list(M.neighbors(v))
        if len(nb)!=2 or nb[0]==nb[1]: 
            return False
        M.remove_node(v); M.add_edge(*nb)
    return M.number_of_nodes()==4 and M.number_of_edges()==6 and nx.is_isomorphic(nx.Graph(M),K4) and nx.Graph(M).number_of_edges()==6
for line in sys.stdin:
    G=nx.from_graph6_bytes(line.strip().encode()); E=list(G.edges()); c=0
    for r in range(6,len(E)+1):
        for S in itertools.combinations(E,r):
            if isK4sub(S): c+=1
    print(line.strip(),c)
