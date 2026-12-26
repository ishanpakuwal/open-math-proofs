"""Lists candidate maximum avoidable sets Pi = S_k minus T (|T| = k) for totally vincular cyclic patterns.
T must contain exactly one pattern with its 1 in each position and one with its k in each position
(otherwise Pi contains Li's unavoidable set Pi_{i,k} or its complement). For each such T we search for
cyclic permutations of each length n in the given list whose k-windows all lie in T (closed walks in the
overlap graph, then an acyclicity test). T is kept if such a permutation exists for some n in the last k
lengths. This is evidence only: "avoidable" means infinitely many n.
Usage: python3 enumerate_max_avoidable.py k n1,n2,...   Patterns are printed 0-indexed."""
import itertools,sys
import networkx as nx
def std(s):
    r=sorted(s); return tuple(r.index(x) for x in s)
k=int(sys.argv[1]); NS=list(map(int,sys.argv[2].split(',')))
P=list(itertools.permutations(range(k)))
ov={p:{q for q in P if std(p[1:])==std(q[:-1])} for p in P}
by=[[p for p in P if p.index(0)==i] for i in range(k)]
def real(walk):
    n=len(walk);G=nx.DiGraph()
    for j,t in enumerate(walk):
        pos=[(j+a)%n for a in range(k)]
        o=sorted(range(k),key=lambda a:t[a])
        for a,b in zip(o,o[1:]): G.add_edge(pos[a],pos[b])
    return nx.is_directed_acyclic_graph(G)
def ok(Ts,n):
    T=list(Ts)
    def dfs(w):
        if len(w)==n: return w[0] in ov[w[-1]] and real(w)
        for q in ov[w[-1]]:
            if q in Ts and dfs(w+[q]): return True
        return False
    return any(dfs([s]) for s in T)
res=[]
def rec(i,T,maxpos):
    if i==k:
        Ts=frozenset(T)
        # every element needs an in and out overlap edge within T
        if all(ov[t]&Ts for t in T) and all(any(t in ov[u] for u in T) for t in T):
            good=[n for n in NS if ok(Ts,n)]
            if good and max(good)>=NS[-1]-k+1: res.append(Ts)
        return
    for p in by[i]:
        m=p.index(k-1)
        if m in maxpos: continue
        rec(i+1,T+[p],maxpos|{m})
rec(0,[],set())
rot=lambda p:frozenset(p[i:]+p[:i] for i in range(k))
vs=lambda p:frozenset(tuple((x+s)%k for x in p) for s in range(k))
nr=sum(1 for T in res if any(T==rot(p) for p in T)); nv=sum(1 for T in res if any(T==vs(p) for p in T))
print(k,len(res),"rot",nr,"valshift",nv)
for T in res:
    if not any(T==rot(p) for p in T) and not any(T==vs(p) for p in T): print("OTHER",sorted(T))
