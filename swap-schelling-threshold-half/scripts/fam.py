import networkx as nx,sys
def fam(j):
    g=nx.Graph(); a,b,c=0,1,2; g.add_edges_from([(0,1),(1,2),(0,2),(0,3),(1,4),(2,5)])
    v=6
    for _ in range(j):
        g.add_edge(v,v+1)
        for t in (0,1,2): g.add_edge(v,t); g.add_edge(v+1,t)
        v+=2
    return g
for j in range(int(sys.argv[1]),int(sys.argv[2])):
    print(nx.to_graph6_bytes(fam(j),header=False).decode().strip())
