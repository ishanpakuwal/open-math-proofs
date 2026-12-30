import networkx as nx, itertools
from math import factorial as f
from collections import Counter
def rk(g): return g.number_of_nodes()-nx.number_connected_components(g)
def chi2(g):  # P(g;2)
    return 2**nx.number_connected_components(g) if nx.is_bipartite(g) else 0
def good(g): return all(rk(g.subgraph([u for u in g if u!=v])) >= 2 for v in g)
def nbcount(d,edges):
    em=[(1<<i)|(1<<j) for i,j in edges]; full=(1<<d)-1
    has=lambda B:any(e&B==e for e in em)
    V=[S for S in range(1,full) if has(S) or has(full^S)]
    N=Counter()
    for S in V:
        for T in V:
            if S!=T and S&T==S and (has(S) or has(T^S) or has(full^T)):
                N[S]+=1; N[T]+=1
    return V,N,em,full
bad=0
for d in (5,6,7):
    cnt=0
    for g in nx.graph_atlas_g():
        if g.number_of_nodes()!=d or g.number_of_edges()==0: continue
        E=list(g.edges()); V,N,em,full=nbcount(d,E)
        thr=2**(d-2)
        # Step 1
        for S in V:
            s=bin(S).count('1')
            if 2<=s<=d-2: assert N[S]<=thr
        for v in range(d):
            gv=g.subgraph([u for u in g if u!=v])
            for S in ((1<<v), full^(1<<v)):
                if S in N:
                    assert N[S]==2**(d-1)-2-chi2(gv)
                    assert (N[S]>thr)==(rk(gv)>=2)
        big=sum(1 for S in V if N[S]>thr)
        isg=good(g); assert (big==2*d)==isg
        if not isg: continue
        cnt+=1
        # Step 2: bipartite extreme graph: {v}~{w}^c iff v!=w and e(G-v-w)>0; min degree >= d-2
        e=len(E)
        for v in range(d):
            nbrs=[w for w in range(d) if w!=v and any(not ({v,w}&set(ed)) for ed in E)]
            assert len(nbrs)>=d-2
    print(d,"good graphs:",cnt,"steps 1-2 OK")
