import sys, itertools, networkx as nx
from pysat.solvers import Cadical153
def is_comparability(G):
    E=list(G.edges()); idx={}
    for i,(u,v) in enumerate(E): idx[(u,v)]=i+1; idx[(v,u)]=-(i+1)  # var true = u->v
    s=Cadical153()
    for b in G:
        nb=list(G[b])
        for a,c in itertools.combinations(nb,2):
            if not G.has_edge(a,c):
                # a-b-c with ac nonedge: a->b iff c->b
                x=idx[(a,b)]; y=idx[(c,b)]
                s.add_clause([-x,y]); s.add_clause([x,-y])
    # transitivity: a->b, b->c, with ac edge => a->c (forcing above handles nonedges)
    for a,b,c in itertools.permutations(G,3):
        if G.has_edge(a,b) and G.has_edge(b,c) and G.has_edge(a,c):
            s.add_clause([-idx[(a,b)],-idx[(b,c)],idx[(a,c)]])
    return s.solve()
for g in sys.argv[1:]:
    G=nx.from_graph6_bytes(g.encode())
    print(g, 'cocomparability' if is_comparability(nx.complement(G)) else 'not cocomp')
