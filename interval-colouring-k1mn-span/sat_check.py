import sys, itertools
from math import gcd
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
def solve(m,n,t):
    V=['u']+[('a',i) for i in range(m)]+[('b',j) for j in range(n)]
    E=[('u',('a',i)) for i in range(m)]+[('u',('b',j)) for j in range(n)]+[(('a',i),('b',j)) for i in range(m) for j in range(n)]
    pool=IDPool(); x=lambda e,c: pool.id(('x',e,c))
    cl=[]
    for e in E:
        lits=[x(e,c) for c in range(1,t+1)]
        cl+=CardEnc.equals(lits,1,vpool=pool,encoding=EncType.pairwise).clauses
    inc={v:[e for e in E if v in e] for v in V}
    for v in V:
        d=len(inc[v])
        for c in range(1,t+1):
            for e1,e2 in itertools.combinations(inc[v],2): cl.append([-x(e1,c),-x(e2,c)])
        ss=[pool.id(('s',v,j)) for j in range(1,t-d+2)]
        if not ss: return False
        cl.append(ss)
        for j1,j2 in itertools.combinations(ss,2): cl.append([-j1,-j2])
        for j in range(1,t-d+2):
            s=pool.id(('s',v,j))
            for c in range(1,t+1):
                if not (j<=c<=j+d-1):
                    for e in inc[v]: cl.append([-s,-x(e,c)])
    cl.append([x(e,1) for e in E]); cl.append([x(e,t) for e in E])
    with Cadical153(bootstrap_with=cl) as S: return S.solve()
for m in range(1,7):
  for n in range(m,9):
    if gcd(m+1,n+1)!=1: continue
    res=[t for t in range(m+n, m+n+min(m,n)+2) if solve(m,n,t)]
    print(m,n,res,flush=True)
