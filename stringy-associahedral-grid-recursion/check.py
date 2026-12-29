# Exact checks (rational arithmetic, Gaussian rationals for sigma = +-i).
# m(poly) = Mizera's diagram sum: dissections into odd cells, each chord u = cot(pi a' X),
# each (2p+1)-cell weight Catalan C_{p-1}.  Run: python3 check.py
import random, itertools
from fractions import Fraction as F
from math import comb
random.seed(1)
def key(a,b): return (min(a,b),max(a,b))
def w(s): return comb(s-3,(s-3)//2)//((s-3)//2+1) if s%2==1 and s>=3 else 0
memo={}
def m(poly,u):
    k=(poly,id(u))
    if k in memo: return memo[k]
    n=len(poly)
    if n<=2: return 1
    tot=0
    for r in range(1,n-1):
        for S in itertools.combinations(range(1,n-1),r):
            R=[0]+list(S)+[n-1]
            if w(len(R))==0: continue
            t=w(len(R))
            for a,b in zip(R,R[1:]):
                if b-a>=2: t*=u[key(poly[a],poly[b])]*m(poly[a:b+1],u)
            tot+=t
    memo[k]=tot; return tot
class G:  # Gaussian rationals a+bi
    def __init__(s,a,b=0): s.a=F(a); s.b=F(b)
    def __add__(s,o): o=o if isinstance(o,G) else G(o); return G(s.a+o.a,s.b+o.b)
    __radd__=__add__
    def __sub__(s,o): o=o if isinstance(o,G) else G(o); return G(s.a-o.a,s.b-o.b)
    def __mul__(s,o): o=o if isinstance(o,G) else G(o); return G(s.a*o.a-s.b*o.b,s.a*o.b+s.b*o.a)
    __rmul__=__mul__
    def __neg__(s): return G(-s.a,-s.b)
    def __eq__(s,o): o=o if isinstance(o,G) else G(o); return s.a==o.a and s.b==o.b
def rnd(n):
    return {(a,b):F(random.randint(-40,40),random.randint(1,9)) for a in range(1,n+1) for b in range(a+1,n+1)}
for n in range(4,9):
    # 1. the conjecture (paper's recursion) in cot variables
    u=rnd(n); memo.clear()
    lhs=m(tuple(range(1,n+1)),u); rhs=0
    for i in range(4,n+1):
        v=dict(u)
        for j in range(4,n+1):
            if j!=i: v[key(2,j)]=(u[key(2,j)]*u[key(2,i)]+1)/(u[key(2,i)]-u[key(2,j)])
        rhs+=(u[(1,3)]+u[key(2,i)])*m(tuple(range(2,i+1)),v)*m(tuple(list(range(i,n+1))+[1,2]),v)
    ok1=(lhs==rhs)
    # 2. Lemma 3 (vertex lemma) with sigma = i
    s=G(0,1); ug={k:G(x) for k,x in u.items()}
    for j in range(4,n+1): ug[key(2,j)]=-s
    memo.clear()
    ok2=(m(tuple(range(1,n+1)),ug)==(ug[(1,3)]-s)*m(tuple([1]+list(range(3,n+1))),ug))
    # 3. rotation invariance
    memo.clear(); p=tuple(range(1,n+1))
    ok3=(m(p,u)==m(p[1:]+p[:1],u))
    print(n,"conjecture",ok1,"vertex lemma",ok2,"rotation",ok3)
