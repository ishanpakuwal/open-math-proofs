import networkx as nx, sys
from sub import Hgraph, Ggraph
from chain import rho
def e(v,P):
    if v[0]=='p': return 0 if v[1]==0 else v[1]+1
    if v[0] in ('x','y'): return 1
    if v[0]=='s': return v[1]
for P in [4,6,8,10,14,22]:
    n=P+2; H=Hgraph(P,n); G=Ggraph(P,n)
    d=dict(nx.all_pairs_shortest_path_length(H))
    ok=all(d[u][v]<=max(abs(e(u,P)-e(v,P))+1,2) for u in H for v in H)
    maxe=max(e(v,P) for v in H)
    sizes=[P+2]+[ (P+2)//2 ]+[ (P+2)//i+1 for i in range(3,P+3)]
    UG=len(G)-sum(s-1 for s in sizes)
    bH=[P+1]+[ (P+1)//i+1 for i in range(2,P+3)]
    LH=len(H)-sum(b-1 for b in bH)
    print(P,"emap ok",ok,"maxe",maxe,"UG",UG,"LH",LH,"gap",LH-UG)
