import itertools, networkx as nx
from functools import lru_cache
def tw(G):
    V=list(G.nodes()); N={v:set(G[v]) for v in V}; idx={v:i for i,v in enumerate(V)}
    n=len(V)
    @lru_cache(None)
    def f(S):  # S = bitmask of eliminated vertices
        if S==(1<<n)-1: return -1
        best=99
        for v in V:
            if S>>idx[v]&1: continue
            # Q(S,v): vertices not in S, not v, reachable from v through S
            seen={v}; st=[v]; q=0
            while st:
                u=st.pop()
                for w in N[u]:
                    if w in seen: continue
                    seen.add(w)
                    if S>>idx[w]&1: st.append(w)
                    else: q+=1
            best=min(best,max(q,f(S|1<<idx[v])))
        return best
    return f(0)
