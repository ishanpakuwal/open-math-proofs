import sys, itertools
from pysat.solvers import Cadical153
def find_cycle(n, adj, L):
    # adj: set of frozenset edges; find cycle of length L, return edge list
    nb=[[v for v in range(n) if frozenset((u,v)) in adj] for u in range(n)]
    for s in range(n):
        path=[s]; used=[False]*n; used[s]=True
        def dfs(u):
            if len(path)==L:
                return s in nb[u]
            for v in nb[u]:
                if v>s and not used[v]:
                    used[v]=True; path.append(v)
                    if dfs(v): return True
                    path.pop(); used[v]=False
            return False
        if dfs(s):
            return [frozenset((path[i],path[(i+1)%L])) for i in range(L)]
    return None
def coloring_exists(n, s, t):
    M={frozenset((2*i,2*i+1)) for i in range(n//2)}
    E=[frozenset(e) for e in itertools.combinations(range(n),2) if frozenset(e) not in M]
    var={e:i+1 for i,e in enumerate(E)}
    S=Cadical153()
    while True:
        if not S.solve(): return None
        m=set(l for l in S.get_model() if l>0)
        red={e for e in E if var[e] in m}|M; blue={e for e in E if var[e] not in m}|M
        c=find_cycle(n,red,s)
        if c: S.add_clause([-var[e] for e in c if e in var]); continue
        c=find_cycle(n,blue,t)
        if c: S.add_clause([var[e] for e in c if e in var]); continue
        return red
def rM(s,t):
    n=max(s,t)
    while coloring_exists(n,s,t) is not None: n+=1
    return n
if __name__=="__main__":
    for s,t in [(3,3),(3,4),(3,5),(4,4),(4,5),(4,6)]:
        print(s,t,rM(s,t),flush=True)
