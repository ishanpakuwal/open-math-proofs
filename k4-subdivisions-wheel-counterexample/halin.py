import networkx as nx, sys
N=int(sys.argv[1])
for T in nx.nonisomorphic_trees(N):
    if any(d==2 for _,d in T.degree()): continue
    if max(d for _,d in T.degree())<3: continue
    # leaf order via DFS from an internal vertex
    r=[v for v in T if T.degree(v)>1][0]
    leaves=[v for v in nx.dfs_preorder_nodes(T,r) if T.degree(v)==1]
    G=T.copy()
    for i in range(len(leaves)): G.add_edge(leaves[i],leaves[(i+1)%len(leaves)])
    E=list(G.edges()); print(N,len(E),' '.join(f'{u} {v}' for u,v in E),'#',max(d for _,d in T.degree()), len(leaves))
