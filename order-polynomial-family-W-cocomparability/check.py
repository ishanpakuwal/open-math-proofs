import itertools, networkx as nx
def inW(G):
    V=list(G.nodes()); E=set(map(frozenset,G.edges()))
    adj=lambda x,y: frozenset((x,y)) in E
    for p in itertools.permutations(V):
        ok=True
        for i in range(len(p)):
            for k in range(i+2,len(p)):
                if adj(p[i],p[k]):
                    for j in range(i+1,k):
                        if not adj(p[i],p[j]) and not adj(p[j],p[k]): ok=False;break
                if not ok:break
            if not ok:break
        if ok: return True
    return False
S=nx.Graph([(0,1),(1,2),(0,3),(3,4),(0,5),(5,6)])
print("S(2,2,2) in W:",inW(S))
# all trees up to 9 vertices: W membership vs caterpillar
bad=0;cnt=0
for n in range(1,10):
    for T in nx.nonisomorphic_trees(n) if n>1 else [nx.empty_graph(1)]:
        core=T.subgraph([v for v in T if T.degree(v)>1])
        cat= n<=2 or core.number_of_nodes()==0 or (nx.is_connected(core) and max(dict(core.degree()).values(),default=0)<=2)
        w=inW(T); cnt+=1
        if w!=cat: bad+=1; print("mismatch",n,T.edges())
print("trees checked",cnt,"mismatches",bad)
