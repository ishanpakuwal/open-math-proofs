# Leading coefficient c(G) = lim_{r->0} rho_R(G,r)/r^{N-1}, exact (Fractions), DP over invader sets.
from fractions import Fraction as Fr
import networkx as nx, sys, functools
def lead(G):
    N=G.number_of_nodes(); nb=[list(G[v]) for v in range(N)]; full=(1<<N)-1
    @functools.lru_cache(None)
    def c(s):
        if s==full: return Fr(1)
        b=sum(1 for u in range(N) if not (s>>u)&1 and any((s>>v)&1 for v in nb[u]))
        tot=Fr(0)
        for u in range(N):
            if (s>>u)&1:
                opp=[v for v in nb[u] if not (s>>v)&1]
                for v in opp: tot+=Fr(1,len(opp))*c(s|(1<<v))
        return tot/b
    return sum(c(1<<v) for v in range(N))/N
if __name__=='__main__':
    print('prism',lead(nx.convert_node_labels_to_integers(nx.circular_ladder_graph(3))))
    res=[]
    for G in nx.graph_atlas_g()[1:]:
        if G.number_of_nodes()>=3 and nx.is_connected(G):
            l=lead(nx.convert_node_labels_to_integers(G))
            if l>=1: res.append((G.number_of_nodes(),float(l),l,sorted(d for _,d in G.degree()),sorted(G.edges())))
    for x in sorted(res,key=lambda t:-t[1])[:30]: print(x)
    print(len(res))
