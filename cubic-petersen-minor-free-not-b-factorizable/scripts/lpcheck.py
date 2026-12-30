import sys, itertools, networkx as nx, numpy as np
from scipy.optimize import linprog
def parts(V):
    n=len(V); out=[]
    for S in itertools.combinations(V,n//2):
        if V[0] in S: out.append(frozenset(S))
    return out
def integral(G,E,Hs):
    cross=lambda e,h:(e[0] in h)!=(e[1] in h)
    PM=[M for M in itertools.combinations(E,len(G)//2) if len({x for e in M for x in e})==len(G)]
    C=[[set(M) for M in PM if all(cross(e,h) for e in M)] for h in Hs]
    for a in C[0]:
        for b in C[1]:
            if a&b: continue
            for c in C[2]:
                if not (c&a or c&b): return True
    return False
def lp(G,E,Hs):
    # vars y[d][e] for edges crossing Hs[d]; vertex degree in y_d = multiplicity m_d ; sum_d y[d][e]=1
    from collections import Counter
    mult=Counter(Hs); days=list(mult)
    var=[(d,e) for d in days for e in E if (e[0] in d)!=(e[1] in d)]
    idx={x:i for i,x in enumerate(var)}
    A=[];b=[]
    for e in E:
        row=np.zeros(len(var))
        for d in days:
            if (d,e) in idx: row[idx[d,e]]=1
        A.append(row);b.append(1)
    for d in days:
        for v in G:
            row=np.zeros(len(var))
            for e in E:
                if v in e and (d,e) in idx: row[idx[d,e]]=1
            A.append(row);b.append(mult[d])
    if not var: return False
    r=linprog(np.zeros(len(var)),A_eq=np.array(A),b_eq=np.array(b),bounds=(0,None),method='highs')
    return r.status==0
for line in sys.stdin:
    G=nx.from_graph6_bytes(line.strip().encode()); V=sorted(G); E=sorted(tuple(sorted(e)) for e in G.edges())
    P=parts(V); bad=None; nlp=0
    for Hs in itertools.combinations_with_replacement(P,3):
        if lp(G,E,Hs):
            nlp+=1
            if not integral(G,E,Hs): bad=Hs;break
    print(line.strip(),len(G),'planar',nx.check_planarity(G)[0],'conn',nx.node_connectivity(G),'LPfeasible',nlp,'counterexample',[sorted(h) for h in bad] if bad else None,flush=True)
