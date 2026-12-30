import itertools, networkx as nx
from ortools.sat.python import cp_model
def check(G,pat,n=6):
    seen=set(); found=[]
    for perm in itertools.permutations(range(n)):
        E=frozenset(frozenset((perm[u],perm[v])) for u,v in G.edges())
        if E in seen: continue
        seen.add(E)
        m=cp_model.CpModel(); P=2*n
        f=[m.NewIntVar(0,P-1,'') for _ in range(n)]; s=[m.NewIntVar(0,P-1,'') for _ in range(n)]
        d=[m.NewBoolVar('') for _ in range(n)]  # double
        for x in range(n):
            m.Add(s[x]>f[x]).OnlyEnforceIf(d[x]); m.Add(s[x]==f[x]).OnlyEnforceIf(d[x].Not())
        occ=[(x,f[x]) for x in range(n)]+[(x,s[x]) for x in range(n)]
        for x in range(n):
            for y in range(x+1,n):
                for a in (f[x],s[x]):
                    for b in (f[y],s[y]): m.Add(a!=b)
                adj=frozenset((x,y)) in E
                # alternation literal
                # cases: both double: f_x<f_y<s_x<s_y or f_y<f_x<s_y<s_x ; x single,y double: f_y<f_x<s_y ; etc; both single: True
                def LT(p,q):
                    b=m.NewBoolVar(''); m.Add(p<q).OnlyEnforceIf(b); m.Add(p>q).OnlyEnforceIf(b.Not()); return b
                l=lambda p,q: LT(p,q)
                A1=m.NewBoolVar(''); m.AddBoolAnd([l(f[x],f[y]),l(f[y],s[x]),l(s[x],s[y])]).OnlyEnforceIf(A1)
                m.AddBoolOr([l(f[x],f[y]).Not(),l(f[y],s[x]).Not(),l(s[x],s[y]).Not(),A1])
                A2=m.NewBoolVar(''); m.AddBoolAnd([l(f[y],f[x]),l(f[x],s[y]),l(s[y],s[x])]).OnlyEnforceIf(A2)
                m.AddBoolOr([l(f[y],f[x]).Not(),l(f[x],s[y]).Not(),l(s[y],s[x]).Not(),A2])
                A3=m.NewBoolVar(''); m.AddBoolAnd([l(f[y],f[x]),l(f[x],s[y])]).OnlyEnforceIf(A3)
                m.AddBoolOr([l(f[y],f[x]).Not(),l(f[x],s[y]).Not(),A3])
                A4=m.NewBoolVar(''); m.AddBoolAnd([l(f[x],f[y]),l(f[y],s[x])]).OnlyEnforceIf(A4)
                m.AddBoolOr([l(f[x],f[y]).Not(),l(f[y],s[x]).Not(),A4])
                # case split on doubles
                if adj:
                    m.AddBoolOr([A1,A2]).OnlyEnforceIf([d[x],d[y]])
                    m.AddBoolOr([A3]).OnlyEnforceIf([d[x].Not(),d[y]])
                    m.AddBoolOr([A4]).OnlyEnforceIf([d[x],d[y].Not()])
                    pass
                else:
                    m.AddBoolOr([d[x],d[y]])
                    m.AddBoolAnd([A1.Not(),A2.Not()]).OnlyEnforceIf([d[x],d[y]])
                    m.AddBoolAnd([A3.Not()]).OnlyEnforceIf([d[x].Not(),d[y]])
                    m.AddBoolAnd([A4.Not()]).OnlyEnforceIf([d[x],d[y].Not()])
        # pattern avoidance over occurrences of distinct letters
        order={'132':(0,2,1),'123':(0,1,2)}[pat]  # value ranks at positions i<j<k
        for trip in itertools.permutations(range(n),3):
            vals=sorted(trip)
            # letters at positions i<j<k must be vals[order[0]],vals[order[1]],vals[order[2]]
            if tuple(vals[r] for r in order)!=trip: continue
            A,B,C=trip
            for pa in (f[A],s[A]):
                for pb in (f[B],s[B]):
                    for pc in (f[C],s[C]):
                        b1=m.NewBoolVar('');b2=m.NewBoolVar('')
                        m.Add(pa<pb).OnlyEnforceIf(b1);m.Add(pa>pb).OnlyEnforceIf(b1.Not())
                        m.Add(pb<pc).OnlyEnforceIf(b2);m.Add(pb>pc).OnlyEnforceIf(b2.Not())
                        m.AddBoolOr([b1.Not(),b2.Not()])
        sol=cp_model.CpSolver(); st=sol.Solve(m)
        if st in (cp_model.OPTIMAL,cp_model.FEASIBLE): found.append(perm)
        elif st!=cp_model.INFEASIBLE: return 'unknown'
    return found, len(seen)
tests={'K33':nx.complete_bipartite_graph(3,3),'K222':nx.complete_multipartite_graph(2,2,2),'K24':nx.complete_bipartite_graph(2,4),'K15':nx.star_graph(5),'C6':nx.cycle_graph(6),'K6':nx.complete_graph(6)}
for nm,G in tests.items():
    for p in ('132','123'):
        r=check(G,p); print(nm,p,'representable' if r[0] else 'NOT', r[1])
