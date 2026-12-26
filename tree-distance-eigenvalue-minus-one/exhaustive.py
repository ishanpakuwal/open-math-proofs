import numpy as np, networkx as nx, random, itertools
def mult(T):
    D=np.array(nx.floyd_warshall_numpy(T)); ev=np.linalg.eigvalsh(D)
    return int(np.sum(abs(ev+1)<1e-7))
# exhaustive up to 4n+2 = 14
fam={2:[nx.path_graph(2)]}
seen={}
for n in range(1,4):
    new=[];canon=set()
    for T in fam[4*n-2]:
        m=T.number_of_nodes()
        for v in T.nodes():
            H=T.copy(); H.add_edges_from([(v,m),(m,m+1),(m+1,m+2),(m+2,m+3)])
            c=nx.weisfeiler_lehman_graph_hash(H)
            if c in canon: continue
            canon.add(c); new.append(H)
    fam[4*n+2]=new
    ms=[mult(T) for T in new]
    print(4*n+2,len(new),sorted(set(ms)))
for n in range(4,6):
    new=[];canon=set()
    for T in fam[4*n-2]:
        m=T.number_of_nodes()
        for v in T.nodes():
            H=T.copy(); H.add_edges_from([(v,m),(m,m+1),(m+1,m+2),(m+2,m+3)])
            c=nx.weisfeiler_lehman_graph_hash(H)
            if c in canon: continue
            canon.add(c); new.append(H)
    fam[4*n+2]=new
    ms=[mult(T) for T in new]
    from collections import Counter
    print(4*n+2,len(new),Counter(ms))
