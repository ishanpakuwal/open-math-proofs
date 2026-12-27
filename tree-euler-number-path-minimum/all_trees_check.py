import networkx as nx, sys
def E(T):
    n=T.number_of_nodes(); col=nx.bipartite.color(T)
    # predecessors: v in V2 (col 1) must exceed neighbours in V1
    pred=[0]*n
    for u,v in T.edges():
        if col[u]==0: pred[v]|=1<<u
        else: pred[u]|=1<<v
    dp=[0]*(1<<n); dp[0]=1
    for S in range(1<<n):
        c=dp[S]
        if not c: continue
        for v in range(n):
            if not S>>v&1 and pred[v]&S==pred[v]: dp[S|1<<v]+=c
    return dp[-1]
for n in range(2,int(sys.argv[1])+1):
    vals=sorted((E(T),T) for T in nx.nonisomorphic_trees(n)) if False else None
    best=None; cnt=0; second=None
    res=[]
    for T in nx.nonisomorphic_trees(n):
        res.append((E(T), sorted(d for _,d in T.degree())))
    res.sort()
    if len(res)<2: continue
    print(n, res[0][0], res[0][1][-3:], res[1][0], res[1][1][-3:], "ntrees",len(res))
