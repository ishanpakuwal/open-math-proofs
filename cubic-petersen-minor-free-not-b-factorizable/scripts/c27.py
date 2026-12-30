import sys, itertools, networkx as nx, numpy as np
from scipy.optimize import linprog
from collections import Counter
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def lp(G,E,Hs):
    mult=Counter(Hs); days=list(mult)
    var=[(d,e) for d in days for e in E if (e[0] in d)!=(e[1] in d)]
    idx={x:i for i,x in enumerate(var)}; A=[];b=[]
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
    r=linprog(np.zeros(len(var)),A_eq=np.array(A),b_eq=np.array(b),bounds=(0,None),method='highs')
    return r.status==0
def dcover(G,E,Hs):
    # 6 matchings, 2 per listed day (with multiplicity), double cover
    S=Cadical153(); top=[0]
    def nv(): top[0]+=1; return top[0]
    m={(i,e):nv() for i in range(6) for e in E}
    for i in range(6):
        h=Hs[i//2]
        for e in E:
            if (e[0] in h)==(e[1] in h): S.add_clause([-m[i,e]])
    def eq(l,k):
        enc=CardEnc.equals(lits=l,bound=k,top_id=top[0],encoding=EncType.seqcounter); top[0]=max(top[0],enc.nv); S.append_formula(enc.clauses)
    for i in range(6):
        for v in G: eq([m[i,e] for e in E if v in e],1)
    for e in E: eq([m[i,e] for i in range(6)],2)
    return S.solve()
for line in sys.stdin:
    G=nx.from_graph6_bytes(line.strip().encode()); V=sorted(G); E=sorted(tuple(sorted(e)) for e in G.edges())
    P=[frozenset(S) for S in itertools.combinations(V,len(V)//2) if 0 in S]
    cr={h:frozenset(e for e in E if (e[0] in h)!=(e[1] in h)) for h in P}
    nl=0;bad=None
    for Hs in itertools.combinations_with_replacement(P,3):
        if len(cr[Hs[0]]|cr[Hs[1]]|cr[Hs[2]])<len(E): continue
        if not lp(G,E,Hs): continue
        nl+=1
        if not dcover(G,E,Hs): bad=Hs; break
    print(line.strip(),len(G),'LPfeasible',nl,'c27counterexample',[sorted(h) for h in bad] if bad else None,flush=True)
