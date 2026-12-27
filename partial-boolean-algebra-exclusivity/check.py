"""Exact check of the two counterexamples, independent of the Lean file (needs networkx).
Builds each algebra by gluing Boolean blocks, tests the partial Boolean algebra axioms, and computes the
largest probability sum over sets of pairwise exclusive elements in the given state."""
import itertools
import networkx as nx
from fractions import Fraction as Fr
def build(blocks, glue):
    """blocks: name -> atoms; glue: list of ((block,set),(block,set)) identified (complements follow)."""
    par={}
    def f(x):
        while par.setdefault(x,x)!=x: x=par[x]
        return x
    full={b:frozenset(a) for b,a in blocks.items()}
    for b in blocks:
        for r in range(len(blocks[b])+1):
            for s in itertools.combinations(blocks[b],r): f((b,frozenset(s)))
    b0=next(iter(blocks))
    G=[((b0,frozenset()),(b,frozenset())) for b in blocks]+[((x,frozenset(s)),(y,frozenset(t))) for (x,s),(y,t) in glue]
    for (x,s),(y,t) in G:
        par[f((x,s))]=f((y,t)); par[f((x,full[x]-s))]=f((y,full[y]-t))
    return full,f,list(par)
def analyse(blocks,glue,nu):
    full,f,raw=build(blocks,glue)
    cl={}
    for r in raw: cl.setdefault(f(r),[]).append(r)
    ids={k:i for i,k in enumerate(cl)}; n=len(ids)
    rep=[dict(v) for v in cl.values()]
    assert all(len(rep[i])==len(v) for i,v in enumerate(cl.values())), "block collapses"
    id_=lambda b,s: ids[f((b,frozenset(s)))]
    com=[[bool(set(rep[i])&set(rep[j])) for j in range(n)] for i in range(n)]
    # operations well defined on overlaps
    for i in range(n):
        for j in range(n):
            m={id_(b,rep[i][b]&rep[j][b]) for b in set(rep[i])&set(rep[j])}
            assert len(m)<=1
        assert len({id_(b,full[b]-rep[i][b]) for b in rep[i]})==1
    # every pairwise commeasurable set lies in one block (maximal cliques)
    g=nx.Graph(); g.add_nodes_from(range(n)); g.add_edges_from((i,j) for i in range(n) for j in range(i) if com[i][j])
    for c in nx.find_cliques(g): assert set.intersection(*[set(rep[i]) for i in c]), "clique not in a block"
    le=lambda i,j: any(rep[i][b]<=rep[j][b] for b in set(rep[i])&set(rep[j]))
    neg=[id_(b,full[b]-s) for i in range(n) for b,s in [next(iter(rep[i].items()))]]
    LE=[[le(i,j) for j in range(n)] for i in range(n)]
    ex=[[any(LE[i][c] and LE[j][neg[c]] for c in range(n)) for j in range(n)] for i in range(n)]
    v=[]
    for i in range(n):
        s={sum(nu[b][a] for a in S) for b,S in rep[i].items()}; assert len(s)==1,(rep[i],s); v.append(s.pop())
    for b in blocks: assert sum(nu[b].values())==1 and min(nu[b].values())>=0
    h=nx.Graph(); h.add_nodes_from(range(n)); h.add_edges_from((i,j) for i in range(n) for j in range(i) if ex[i][j])
    M=max(sum(v[i] for i in c) for c in nx.find_cliques(h))
    bad=[(rep[i],rep[j]) for i in range(n) for j in range(i) if ex[i][j] and not com[i][j]]
    return n,M,len(bad),id_,ex,com,v,rep
H=Fr(1,2)
r=analyse({'1':['a','x','C'],'2':['b','y','c']},[(('1',['C']),('2',['b','y']))],{'1':dict(a=Fr(1,3),x=Fr(1,3),C=Fr(1,3)),'2':dict(b=Fr(1,6),y=Fr(1,6),c=Fr(2,3))})
print("first algebra: elements",r[0],"| largest exclusive sum in a sample state",r[1],"| exclusive pairs that are not commeasurable",r[2])
assert r[:3]==(12,1,4)
p=dict(zip(['00','01','10','11'],[Fr(1,10),Fr(2,10),Fr(3,10),Fr(4,10)])); q={'00':Fr(1,10),'01':Fr(3,10),'10':Fr(1,10),'11':Fr(5,10)}
r=analyse({'AB':list(p),'BC':list(q)},[(('AB',['00','10']),('BC',['00','01']))],{'AB':p,'BC':q})
print("measurements A-B-C: elements",r[0],"| largest exclusive sum in a sample state",r[1],"| exclusive pairs that are not commeasurable",r[2])
assert r[1]==1 and r[2]>0
bl={'0':['ab','aB','Ab','AB'],'1':['a','x','C'],'2':['c','y','c1'],'3':['b','z','D'],'4':['c','w','c2']}
gl=[(('0',['ab','aB']),('1',['a'])),(('1',['a','x']),('2',['c1'])),(('0',['ab','Ab']),('3',['b'])),(('3',['b','z']),('4',['c2'])),(('2',['c']),('4',['c']))]
nu={'0':dict(ab=0*H,aB=H,Ab=H,AB=0*H),'1':dict(a=H,x=0*H,C=H),'2':dict(c=H,y=0*H,c1=H),'3':dict(b=H,z=0*H,D=H),'4':dict(c=H,w=0*H,c2=H)}
r=analyse(bl,gl,nu); print("second algebra: elements",r[0],"| largest exclusive sum in the state",r[1],"| exclusive pairs that are not commeasurable",r[2])

assert r[0]==30 and r[1]==1
id_,ex,com,v=r[3:7]
a,b,c,ab=id_('0',['ab','aB']),id_('0',['ab','Ab']),id_('2',['c']),id_('0',['ab','aB','Ab'])
assert ex[a][c] and ex[b][c] and com[a][b] and not ex[ab][c]
print("second algebra: nu(a or b) + nu(c) =",v[ab]+v[c],"although a and b are both exclusive with c")
assert v[ab]+v[c]==Fr(3,2)
print("all checks passed")
