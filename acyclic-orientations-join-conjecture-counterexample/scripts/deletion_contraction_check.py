# independent count: a(G) via deletion-contraction a(G)=a(G-e)+a(G/e), memoized on edge sets
import sys
from functools import lru_cache
sys.setrecursionlimit(100000)
def canon(edges):
    return frozenset(edges)
@lru_cache(None)
def a(edges):
    if not edges: return 1
    e=min(edges, key=lambda t: (t[0],t[1]))
    u,v=e
    rest=edges-{e}
    # contraction: merge v into u
    con=set()
    for (x,y) in rest:
        x2=u if x==v else x; y2=u if y==v else y
        if x2!=y2: con.add((min(x2,y2),max(x2,y2)))
    return a(frozenset(rest))+a(frozenset(con))
def multipartite(parts):
    lab=[];c=0
    for i,p in enumerate(parts):
        lab+= [i]*p
    n=len(lab)
    return frozenset((i,j) for i in range(n) for j in range(i+1,n) if lab[i]!=lab[j])
for P in ([4,1,1,1,1],[3,3,2],[4,1,1,1,1,1],[3,3,2,1]):
    print(P, a(multipartite(P)))
