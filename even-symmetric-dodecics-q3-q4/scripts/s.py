import sympy as sp, itertools, cvxpy as cp, numpy as np, sys
n=int(sys.argv[1]); X=sp.symbols('x0:%d'%n)
M=lambda k: sum(x**k for x in X)
Q=sp.expand((M(2)**3-5*M(2)*M(4)+6*M(6))*(M(2)**3-7*M(2)*M(4)+12*M(6)))
P=sp.Poly(Q,*X); coef=dict(P.terms())
mons=[e for e in itertools.product(range(7),repeat=n) if sum(e)==6]
# group by parity class
from collections import defaultdict
cls=defaultdict(list)
for e in mons: cls[tuple(a%2 for a in e)].append(e)
Gs={}; cons=[]; expr=defaultdict(lambda:0)
for k,L in cls.items():
    G=cp.Variable((len(L),len(L)),symmetric=True); Gs[k]=(G,L); cons.append(G>>0)
    for i,a in enumerate(L):
        for j,b in enumerate(L):
            expr[tuple(x+y for x,y in zip(a,b))]+=G[i,j]
keys=set(expr)|set(coef)
for e in keys: cons.append(expr[e]==float(coef.get(e,0)) if e in expr else None) if e in expr else print("missing",e)
cons=[c for c in cons if c is not None]
t=cp.Variable()
# maximize min eigen margin
cons2=[c for c in cons]
prob=cp.Problem(cp.Maximize(t),[c for c in cons if not isinstance(c,cp.constraints.PSD)]+[Gs[k][0]-t*np.eye(len(Gs[k][1]))>>0 for k in Gs])
prob.solve(solver='CLARABEL')
print(n,prob.status,t.value)
