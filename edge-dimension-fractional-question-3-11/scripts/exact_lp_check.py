import sys
from fractions import Fraction as Fr
exec(open(__import__('os').path.join(__import__('os').path.dirname(__file__) or '.','search_small_graphs.py')).read().split("for line in sys.stdin")[0])
def exact(n,F):
    F=sorted(set(F),key=sorted)
    A=[[-1 if v in s else 0 for v in range(n)] for s in F]
    r=linprog(np.ones(n),A_ub=A,b_ub=-np.ones(len(F)),bounds=[(0,1)]*n,method='highs')
    g=[Fr(x).limit_denominator(100) for x in r.x]
    y=[Fr(-x).limit_denominator(100) for x in r.ineqlin.marginals]
    z=[Fr(-x).limit_denominator(100) for x in r.upper.marginals]  # dual for g<=1
    assert all(sum(g[v] for v in s)>=1 for s in F) and all(0<=x<=1 for x in g)
    # dual: max sum y - sum z  s.t. for each v: sum_{s∋v} y_s - z_v <= 1, y,z>=0
    assert all(x>=0 for x in y) and all(x>=0 for x in z)
    assert all(sum(y[i] for i,s in enumerate(F) if v in s)-z[v]<=1 for v in range(n))
    P=sum(g); D=sum(y)-sum(z); assert P==D, (P,D)
    return P,g,[(sorted(F[i]),y[i]) for i in range(len(F)) if y[i]]
for s in sys.argv[1:]:
    g=nx.from_graph6_bytes(s.encode()); n,vp,ep=sets(g)
    print(s,"dim",intdim(n,vp),"edim",intdim(n,ep))
    print(" dim_f",exact(n,vp)); print(" edim_f",exact(n,ep))
