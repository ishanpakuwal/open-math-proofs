import itertools,sys
import networkx as nx
exec(open('mec3.py').read().split("tot=bad=0")[0].replace("n=int(sys.argv[1])","n=int(sys.argv[1])"))
tot=bad=0
for key,L in cls.items():
    for G in L:
        for H in L:
            if G is H: continue
            tot+=1
            g=G.copy(); h=H.copy()
            while True:
                cs=[s for s in g if g.out_degree(s)==0 and h.out_degree(s)==0 and set(g.predecessors(s))==set(h.predecessors(s))]
                if not cs: break
                g.remove_node(cs[0]); h.remove_node(cs[0])
            s=[v for v in g if g.out_degree(v)==0][0]
            order={v:i for i,v in enumerate(nx.topological_sort(h))}
            t=max(h.successors(s),key=lambda v:order[v])
            P=set(g.predecessors(s))-{t}
            ok = G.has_edge(t,s) and H.has_edge(s,t) and P==set(G.predecessors(s))-{t}==set(H.predecessors(t))-{s} and good(H,s,P)
            if not ok: bad+=1
print(n,tot,bad)
