import networkx as nx, itertools, sys
from ortools.sat.python import cp_model
def chirho(G, lo=1, hi=None, tl=60):
    V=list(G); d=dict(nx.all_pairs_shortest_path_length(G)); n=len(V)
    hi = hi or n
    m=cp_model.CpModel()
    x={(v,c):m.NewBoolVar("") for v in V for c in range(1,hi+1)}
    u={c:m.NewBoolVar("") for c in range(1,hi+1)}
    for v in V: m.AddExactlyOne(x[v,c] for c in range(1,hi+1))
    for v in V:
        for c in range(1,hi+1): m.AddImplication(x[v,c],u[c])
    for a,b in itertools.combinations(V,2):
        dd=d[a].get(b,10**9)
        for c in range(1,hi+1):
            if dd>c: continue
            m.AddBoolOr([x[a,c].Not(),x[b,c].Not()])
    # color usage: allow any colors; objective = max color used
    K=m.NewIntVar(1,hi,"K")
    for c in range(1,hi+1): m.Add(K>=c).OnlyEnforceIf(u[c])
    m.Minimize(K)
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=8
    r=s.Solve(m)
    return (int(s.ObjectiveValue()), r==cp_model.OPTIMAL, int(s.BestObjectiveBound()))
def contract(G,e):
    H=nx.contracted_nodes(G,e[0],e[1],self_loops=False); return nx.Graph(H)
