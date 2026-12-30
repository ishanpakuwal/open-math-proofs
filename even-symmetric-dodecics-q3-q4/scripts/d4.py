import sympy as sp, itertools, cvxpy as cp, numpy as np, pickle
from collections import defaultdict
n=4; X=sp.symbols('x0:4')
M=lambda k: sum(x**k for x in X)
Q=sp.expand((M(2)**3-5*M(2)*M(4)+6*M(6))*(M(2)**3-7*M(2)*M(4)+12*M(6)))
coef=dict(sp.Poly(Q,*X).terms())
mons=[e for e in itertools.product(range(7),repeat=n) if sum(e)==6]
cls=defaultdict(list)
for e in mons: cls[tuple(a%2 for a in e)].append(e)
# symmetric moments: y depends only on sorted exponent (S4 symmetric functional suffices since Q symmetric)
keys=sorted({tuple(sorted(e)) for e in itertools.product(range(0,13,2),repeat=n) if sum(e)==12})
idx={k:i for i,k in enumerate(keys)}; y=cp.Variable(len(keys)); eps=cp.Variable()
cons=[]; mats={}
for c,L in cls.items():
    m=len(L)
    Mx=[[idx[tuple(sorted(a+b for a,b in zip(L[i],L[j])))] for j in range(m)] for i in range(m)]
    Mm=cp.bmat([[y[Mx[i][j]] for j in range(m)] for i in range(m)])
    cons.append(Mm-eps*np.eye(m)>>0); mats[c]=Mx
LQ=sum(float(v)*y[idx[tuple(sorted(e))]] for e,v in coef.items())
cons+= [LQ==-1, eps<=1]
cp.Problem(cp.Maximize(eps),cons).solve(solver='CLARABEL')
print("eps",eps.value, len(keys))
pickle.dump((keys,y.value,mats,cls),open('dual4.pkl','wb'))
