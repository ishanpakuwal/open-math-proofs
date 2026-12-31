import networkx as nx
from sub import Hgraph, Ggraph
for P in [4,8,10,22]:
    n=P+2; G=Ggraph(P,n); d=dict(nx.all_pairs_shortest_path_length(G))
    pos=lambda j: 0 if j==0 else j+2
    col={}; 
    col[('m',)]=1
    for i in range(1,P+3):
        for j in range(P+1):
            if pos(j)%i==0 and not (i==1 and False):
                col[('p',j,i-1)]=i
    ok=all(d[u][v]>col[u] for u in col for v in col if u!=v and col[u]==col[v])
    rest=[v for v in G if v not in col]
    K=(P+2)+len(rest)
    print(P,"valid",ok,"K",K,"vs UG formula", len(G)-sum(s-1 for s in [P+2,(P+2)//2]+[(P+2)//i+1 for i in range(3,P+3)]))
