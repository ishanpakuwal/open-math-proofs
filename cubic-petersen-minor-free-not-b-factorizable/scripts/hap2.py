import sys, itertools, networkx as nx
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def check(G):
    V=list(G); n=len(V); E=[tuple(e) for e in G.edges()]
    cnt=[0]
    def nv(): cnt[0]+=1; return cnt[0]
    S=Cadical153(); top=[0]
    side=[[nv() for v in V] for d in range(3)]   # side[d][v]
    cr={}
    for d in range(3):
        for (a,b) in E:
            x=nv(); cr[d,(a,b)]=x  # x <-> side differ
            sa,sb=side[d][V.index(a)],side[d][V.index(b)]
            S.add_clause([-x,sa,sb]);S.add_clause([-x,-sa,-sb]);S.add_clause([x,-sa,sb]);S.add_clause([x,sa,-sb])
    def card_eq(lits,k):
        enc=CardEnc.equals(lits=lits,bound=k,top_id=cnt[0],encoding=EncType.seqcounter)
        cnt[0]=max(cnt[0],enc.nv); S.append_formula(enc.clauses)
    for d in range(3): card_eq(side[d],n//2)
    # six matchings m[d][j][e], j=0,1
    m={(d,j,e):nv() for d in range(3) for j in range(2) for e in E}
    for d in range(3):
        for j in range(2):
            for e in E: S.add_clause([-m[d,j,e],cr[d,e]])
            for v in V: card_eq([m[d,j,e] for e in E if v in e],1)
    for e in E: card_eq([m[d,j,e] for d in range(3) for j in range(2)],2)
    # symmetry: vertex 0 home on all days
    for d in range(3): S.add_clause([side[d][0]])
    tries=0
    while S.solve():
        tries+=1
        mod=set(x for x in S.get_model() if x>0)
        H=[[v for i,v in enumerate(V) if side[d][i] in mod] for d in range(3)]
        # integral check: 3-edge-colouring, colour d crosses partition d
        T=Cadical153(); c={(d,e):i+1 for i,(d,e) in enumerate((d,e) for d in range(3) for e in E)}; tc=[len(c)]
        for e in E:
            allowed=[c[d,e] for d in range(3) if ((e[0] in H[d])!=(e[1] in H[d]))]
            T.add_clause(allowed)
            for d in range(3):
                if c[d,e] not in allowed: T.add_clause([-c[d,e]])
        for v in V:
            inc=[e for e in E if v in e]
            for d in range(3):
                for e1,e2 in itertools.combinations(inc,2): T.add_clause([-c[d,e1],-c[d,e2]])
            for e in inc:
                for d1,d2 in itertools.combinations(range(3),2): T.add_clause([-c[d1,e],-c[d2,e]])
        if not T.solve(): return ('NOT_B', H)
        # block this triple of partitions (as ordered sides)
        tm=set(x for x in T.get_model() if x>0)
        S.add_clause([-cr[d,e] for e in E for d in range(3) if c[d,e] in tm])
        if tries>2000000: return ('GAVEUP',tries)
    return ('B-factorizable(w.r.t. double covers)',tries)
if __name__=='__main__':
    for line in sys.stdin:
        G=nx.from_graph6_bytes(line.strip().encode())
        r=check(G); print(line.strip(), len(G), nx.check_planarity(G)[0], r[0], r[1] if r[0]!='B-factorizable(w.r.t. double covers)' else r[1], flush=True)
