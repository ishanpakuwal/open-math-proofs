import sys, itertools, time, networkx as nx
try:
    import cdd.gmp as C; kind='gmp'
except Exception:
    import cdd as C; kind='float'
def facets(n,E):
    P=[[1]+list(x)+[x[i]*x[j] for i,j in E] for x in itertools.product([0,1],repeat=n)]
    M=C.matrix_from_array(P, rep_type=C.RepType.GENERATOR)
    poly=C.polyhedron_from_matrix(M)
    H=C.copy_inequalities(poly)
    return H
if __name__=='__main__':
    g6=sys.argv[1]; G=nx.from_graph6_bytes(g6.encode()); E=sorted(tuple(sorted(e)) for e in G.edges())
    t=time.time(); H=facets(G.number_of_nodes(),E); print(kind,len(H.array),time.time()-t)
