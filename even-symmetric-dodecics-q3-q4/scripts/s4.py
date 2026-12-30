import sympy as sp, itertools, cvxpy as cp, numpy as np, sys
from collections import defaultdict
n=int(sys.argv[1]); X=sp.symbols('x0:%d'%n)
M=lambda k: sum(x**k for x in X)
Q=sp.expand((M(2)**3-5*M(2)*M(4)+6*M(6))*(M(2)**3-7*M(2)*M(4)+12*M(6)))
coef=dict(sp.Poly(Q,*X).terms())
mons=[e for e in itertools.product(range(7),repeat=n) if sum(e)==6]
cls=defaultdict(list)
for e in mons: cls[tuple(a%2 for a in e)].append(e)
zeros=[]
for t in range(1,n+1):
    for S in itertools.combinations(range(n),t):
        for sg in itertools.product([1,-1],repeat=t):
            z=[0]*n
            for i,s in zip(S,sg): z[i]=s
            if Q.subs(dict(zip(X,z)))==0: zeros.append(z)
dz=[z for z in zeros if sum(abs(a) for a in z)==3]
print("double zeros",len(dz))
print("zeros",len(zeros))
Bs={}
for k,L in cls.items():
    rows=[[sp.prod([sp.Integer(z[i])**e[i] for i in range(n)]) for e in L] for z in zeros]
    for z in dz:
        for d in range(n):
            rows.append([ (e[d]*sp.prod([sp.Integer(z[i])**(e[i]-(1 if i==d else 0)) for i in range(n)]) if e[d]>0 else 0) for e in L])
    A=sp.Matrix(rows)
    ns=A.nullspace()
    B=sp.Matrix.hstack(*ns) if ns else sp.zeros(len(L),0)
    Bs[k]=(B,L); print(k,len(L),B.shape[1])
expr=defaultdict(lambda:0); Hs={}; cons=[]; t=cp.Variable()
for k,(B,L) in Bs.items():
    r=B.shape[1]
    if r==0: continue
    H=cp.Variable((r,r),symmetric=True); Hs[k]=H
    Bn=np.array(B.tolist(),dtype=float); G=Bn@H@Bn.T
    cons.append(H-t*np.eye(r)>>0)
    for i,a in enumerate(L):
        for j,b in enumerate(L):
            expr[tuple(x+y for x,y in zip(a,b))]+=G[i,j]
for e in set(expr)|set(coef):
    if e not in expr: print("uncoverable",e,coef[e]); continue
    cons.append(expr[e]==float(coef.get(e,0)))
prob=cp.Problem(cp.Maximize(t),cons); prob.solve(solver='CLARABEL')
print(prob.status,t.value)
import pickle; pickle.dump({k:(Bs[k],Hs[k].value) for k in Hs},open('sol%d.pkl'%n,'wb'))
