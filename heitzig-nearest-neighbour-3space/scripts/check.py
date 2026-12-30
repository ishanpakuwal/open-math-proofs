"""Checks for: Heitzig (arXiv math/0201298) Conjecture 7.
Part 1: every tree on 13 vertices has an exact 'strict unit' placement in R^3
        (neighbours at distance exactly 1, non-neighbours at distance > 1).
Part 2: end-to-end test of the construction in the write-up on random metric
        spaces with at most 13 points (exact rational arithmetic).
Part 3: the 14-point metric space of the sharpness remark (triangle inequality,
        nearest-neighbour graph).
Run: python3 check.py   (needs networkx)"""
import json, random, itertools
from fractions import Fraction as F
import networkx as nx
from networkx.algorithms import isomorphism

def sq(p,q): return sum((a-b)**2 for a,b in zip(p,q))

# ---------- Part 1
data=json.load(open('tree_embeddings_13.json'))
trees=[]
for e in data:
    T=nx.from_graph6_bytes(e['graph6'].encode())
    assert T.number_of_nodes()==13 and nx.is_tree(T)
    P=[tuple(F(x) for x in c) for c in e['coords']]
    for a,b in itertools.combinations(range(13),2):
        d=sq(P[a],P[b])
        if T.has_edge(a,b): assert d==1
        else: assert d>1
    trees.append((T,P))
# all distinct up to isomorphism, and as many as there are trees on 13 vertices
assert len(trees)==1301==sum(1 for _ in nx.nonisomorphic_trees(13))
canon={}
for T,P in trees:
    key=nx.weisfeiler_lehman_graph_hash(T)
    for U,_ in canon.get(key,[]): assert not nx.is_isomorphic(T,U)
    canon.setdefault(key,[]).append((T,P))
print('Part 1: all 1301 trees on 13 vertices placed exactly (edges = 1, non-edges > 1)')

def strict_unit(T):
    """placement of a tree with <= 13 vertices: extend by a path to 13 vertices,
    look up the stored placement, restrict."""
    T2=T.copy(); v=next(iter(T)); k=0
    while T2.number_of_nodes()<13:
        new=('x',k); T2.add_edge(v,new); v=new; k+=1
    for U,P in canon[nx.weisfeiler_lehman_graph_hash(T2)]:
        gm=isomorphism.GraphMatcher(T2,U)
        if gm.is_isomorphic():
            m=gm.mapping; return {u:P[m[u]] for u in T}
    raise Exception

# ---------- Part 2
def nn(D,pts,x): return min((y for y in pts if y!=x), key=lambda y:D(x,y))
def represent(X,d):
    """the construction of the write-up; returns f: X -> Q^3"""
    near={x:nn(lambda a,b:d[frozenset((a,b))],X,x) for x in X}
    G=nx.Graph([(x,near[x]) for x in X])
    f={}; shift=0
    for comp in nx.connected_components(G):
        T=G.subgraph(comp).copy()
        r=next(x for x in comp if near[near[x]]==x); q=near[r]
        phi=strict_unit(T)
        depth={r:0,q:0}; par={}
        for a,b in nx.bfs_edges(T.subgraph(comp),r):
            if b==q: continue
            par[b]=a
        order=[r,q]+[b for a,b in nx.bfs_edges(T,r) if b!=q]
        # depth from the root pair
        for b in order[2:]: depth[b]=depth[par[b]]+1
        eps=F(1,1000)
        while True:
            psi={r:phi[r],q:phi[q]}
            for i,b in enumerate(order[2:]):
                lam=1+eps*(depth[b]+F(i+1,100))
                psi[b]=tuple(psi[par[b]][j]+lam*(phi[b][j]-phi[par[b]][j]) for j in range(3))
            ok=all(nn(lambda a,b:sq(psi[a],psi[b]),comp,x)==near[x] for x in comp)
            if ok: break
            eps/=2
        for x in comp: f[x]=(psi[x][0]+shift,psi[x][1],psi[x][2])
        shift+=1000
    return f,near
random.seed(7); tests=0
for trial in range(300):
    n=random.randint(2,13)
    # random metric space with distinct distances: points in R^m with a random l_p-like
    # metric are not needed; use shortest-path closure of random positive weights
    X=list(range(n)); w={}
    for a,b in itertools.combinations(X,2): w[(a,b)]=w[(b,a)]=F(random.randint(10**6,10**7),10**6)
    for k in X:
        for a in X:
            for b in X:
                if a!=b and a!=k and b!=k and w[(a,k)]+w[(k,b)]<w[(a,b)]: w[(a,b)]=w[(a,k)]+w[(k,b)]
    d={frozenset(e):w[e] for e in w}
    if len(set(d.values()))<len(d): continue
    f,near=represent(X,d)
    assert len(set(f.values()))==n
    for x in X:
        assert nn(lambda a,b:sq(f[a],f[b]),X,x)==near[x]
    tests+=1
print('Part 2: construction verified on',tests,'random metric spaces with 2 to 13 points')

# ---------- Part 3: a 14-point space with no representation in R^3
X=['r','q']+[('c',i) for i in range(12)]
d={}
d[frozenset(('r','q'))]=F(1)
for i in range(12):
    d[frozenset(('r',('c',i)))]=2+F(i,1000)
    d[frozenset(('q',('c',i)))]=F(5,2)+F(i,1000)
for i,j in itertools.combinations(range(12),2):
    d[frozenset((('c',i),('c',j)))]=F(7,2)+F(i*12+j,10**5)
assert len(set(d.values()))==len(d)
for a,b,c in itertools.permutations(X,3):
    assert d[frozenset((a,b))]<=d[frozenset((a,c))]+d[frozenset((c,b))]
near={x:nn(lambda a,b:d[frozenset((a,b))],X,x) for x in X}
assert near['r']=='q' and near['q']=='r' and all(near[('c',i)]=='r' for i in range(12))
print('Part 3: 14-point space is a metric with distinct distances; r has 12 proper children')
