import itertools, networkx as nx
from functools import lru_cache
exec(open("inversion_graphs_check.py").read().split("for fn in sys.argv")[0])
def contains(p,pat):
    k=len(pat)
    for idx in itertools.combinations(range(len(p)),k):
        v=[p[i] for i in idx]
        if all((v[a]<v[b])==(pat[a]<pat[b]) for a in range(k) for b in range(k)): return True
    return False
def fact(p):
    p=list(p)
    if p==[1]: return []
    for a in range(len(p),1,-1):
        r=divide(p,a)
        if r is not None and qf(tuple(r)): return [a]+fact(r)
for line in open('r8.txt'):
    w,c=line.split(':'); c=tuple(int(x) for x in c.split())
    p=[int(x) for x in w]; n=8
    nb=[set() for _ in range(n)]
    G=nx.Graph(); G.add_nodes_from(range(n))
    for i in range(n):
        for j in range(i+1,n):
            if p[i]>p[j]: nb[i].add(j); nb[j].add(i); G.add_edge(i,j)
    f=qf(c); g=nicepeo(n,nb)
    if f!=g:
        pats=[s for s in ['3412','4231','35142','42513','351624'] if contains(p,[int(x) for x in s])]
        print(w, "R=",fact(c), "chordal",nx.is_chordal(G), "patterns",pats, "edges",G.number_of_edges())
