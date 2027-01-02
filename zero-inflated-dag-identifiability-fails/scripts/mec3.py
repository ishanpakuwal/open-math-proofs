import itertools,sys
import networkx as nx
exec(open('mec.py').read().split("n=int(sys.argv[1])")[0])
dsep = nx.is_d_separator if hasattr(nx,'is_d_separator') else nx.d_separated
n=int(sys.argv[1])
cls={}
for sk,g in dags(n): cls.setdefault((sk,vs(g)),[]).append(g)
def good(g,w,P):
    A=set(P)|{w}
    An=set(A)
    for a in A: An|=nx.ancestors(g,a)
    R=An-A
    return (not R) or dsep(g,{w},R,set(P))
tot=bad=0; exs=[]
for key,L in cls.items():
    for G in L:
        for H in L:
            if G is H: continue
            tot+=1; ok=False
            for (w,u) in G.edges():
                if H.has_edge(u,w):
                    P=set(G.predecessors(u))-{w}
                    if P==set(H.predecessors(w))-{u} and (good(G,w,P) or good(H,u,P)): ok=True
            if not ok:
                bad+=1
                if len(exs)<3: exs.append((sorted(G.edges()),sorted(H.edges())))
print(n,tot,bad,exs)
