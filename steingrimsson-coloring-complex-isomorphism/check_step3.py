import networkx as nx
from collections import defaultdict
import sympy as sp
t=sp.symbols('t')
def chrom(g):
    g=nx.Graph(g)
    if g.number_of_edges()==0: return t**g.number_of_nodes()
    u,v=next(iter(g.edges()))
    h=nx.Graph(g); h.remove_edge(u,v)
    c=nx.contracted_nodes(h,u,v,self_loops=False)
    return sp.expand(chrom(h)-chrom(c))
def rk(g): return g.number_of_nodes()-nx.number_connected_components(g)
def good(g): return all(rk(g.subgraph([u for u in g if u!=v]))>=2 for v in g)
# all graphs with <=6 edges, no isolated vertices
levels=[[nx.Graph()]]
for k in range(1,7):
    new=[]
    for g in levels[-1]:
        n=g.number_of_nodes()
        cand=[]
        for u in range(n+2):
            for v in range(u+1,n+2):
                if v>=n+1 and u>=n: pass
                if u>n or v>n+1: continue
                if v==n+1 and u!=n: continue   # two new vertices must be n, n+1
                if g.has_edge(u,v): continue
                h=nx.Graph(g); h.add_edge(u,v); cand.append(h)
        for h in cand:
            if not any(nx.is_isomorphic(h,x) for x in new if x.number_of_nodes()==h.number_of_nodes()
                       and sorted(d for _,d in x.degree())==sorted(d for _,d in h.degree())):
                new.append(h)
    levels.append(new); print(k,len(new))
groups=defaultdict(list)
for k in range(2,7):
    for g in levels[k]:
        if not good(g): continue
        delta=-(-k//2)
        D=[v for v,dg in g.degree() if 2*dg-k in (0,1)]
        if len(D)<3: continue
        key=(k,tuple(sorted(d for _,d in g.degree())),chrom(g))
        groups[key].append(sorted(g.edges()))
for key,L in groups.items(): print(key[0],key[1],len(L),L)
print("collisions:",[L for L in groups.values() if len(L)>1])
