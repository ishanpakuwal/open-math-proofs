import sys, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc
def partitions(n,k,mx=None):
    if mx is None: mx=n
    if k==0:
        if n==0: yield []
        return
    for a in range(min(n-(k-1),mx),0,-1):
        for rest in partitions(n-a,k-1,a): yield [a]+rest
def solve2(n,k):
    s=n-k; sizes=[1]*k
    return solve_inner(n,s,sizes,clique=True)
def solve_inner(n,s,sizes,clique=False):
    V=list(range(n)); top=[0]
    def new(): top[0]+=1; return top[0]
    e={}
    for u,w in itertools.combinations(V,2): e[(u,w)]=e[(w,u)]=new()
    cl=[]
    grp={}
    pos=s
    for gi,sz in enumerate(sizes):
        for x in range(pos,pos+sz): grp[x]=gi
        pos+=sz
    for u,w in itertools.combinations(range(s,n),2):
        if grp[u]!=grp[w]: cl.append([e[(u,w)]])
    # common neighbour vars
    c={}
    for u,w in itertools.combinations(V,2):
        for z in V:
            if z in (u,w): continue
            x=new(); c[(u,w,z)]=x
            cl += [[-x,e[(u,z)]],[-x,e[(w,z)]],[x,-e[(u,z)],-e[(w,z)]]]
        # diameter 2
        cl.append([e[(u,w)]]+[c[(u,w,z)] for z in V if z not in (u,w)])
    # distance-critical: for each v, some nonadjacent pair with unique common neighbour v
    for v in V:
        ors=[]
        for u,w in itertools.combinations([x for x in V if x!=v],2):
            p=new(); ors.append(p)
            cl.append([-p,-e[(u,w)]]); cl.append([-p,c[(u,w,v)]])
            for z in V:
                if z not in (u,w,v): cl.append([-p,-c[(u,w,z)]])
        cl.append(ors)
    S=Cadical153(bootstrap_with=cl)
    if S.solve():
        m=S.get_model(); ms=set(x for x in m if x>0)
        return [(u,w) for u,w in itertools.combinations(V,2) if e[(u,w)] in ms]
    return None

for n in range(int(sys.argv[1]),int(sys.argv[2])+1):
    k=n//2+1
    r=solve(n,0,[1]*0) if False else None
    # clique witness: s = n-k vertices in S, groups = k singletons -> requires k = s+1? use generic: put clique as all-adjacent group set
    import itertools as it
    sizes=None
    r=solve2(n,k)
    print(n,k,'FOUND' if r else 'unsat',flush=True)
    if r: print('EDGES',r); break
