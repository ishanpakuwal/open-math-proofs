import sys,itertools,networkx as nx,numpy as np
from scipy.optimize import linprog
def sets(g):
    n=g.number_of_nodes(); D=dict(nx.all_pairs_shortest_path_length(g))
    V=list(range(n))
    vp=[frozenset(z for z in V if D[x][z]!=D[y][z]) for x,y in itertools.combinations(V,2)]
    E=list(g.edges())
    de=lambda z,e:min(D[z][e[0]],D[z][e[1]])
    ep=[frozenset(z for z in V if de(z,e)!=de(z,f)) for e,f in itertools.combinations(E,2)]
    return n,vp,ep
def intdim(n,F):
    F=list(set(F))
    for k in range(1,n+1):
        for R in itertools.combinations(range(n),k):
            Rs=set(R)
            if all(Rs&s for s in F): return k
def fracdim(n,F):
    F=list(set(F))
    A=[[-1 if v in s else 0 for v in range(n)] for s in F]
    r=linprog(np.ones(n),A_ub=A,b_ub=-np.ones(len(F)),bounds=[(0,1)]*n,method='highs')
    return r.fun
for line in sys.stdin:
    s=line.strip().encode(); g=nx.from_graph6_bytes(s)
    if g.number_of_edges()<2: continue
    n,vp,ep=sets(g)
    d=intdim(n,vp); e=intdim(n,ep); df=fracdim(n,vp); ef=fracdim(n,ep)
    if (d>e and df<ef-1e-7) or (d<e and df>ef+1e-7) or (d==e and abs(df-ef)>1e-7) or (d!=e and abs(df-ef)<1e-7):
        tag=('A' if d>e and df<ef-1e-7 else 'B' if d<e and df>ef+1e-7 else 'C' if d==e else 'D')
        print(tag,line.strip(),d,e,round(df,4),round(ef,4),flush=True)
