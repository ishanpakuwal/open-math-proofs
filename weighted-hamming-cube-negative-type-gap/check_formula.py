import itertools, random, numpy as np, sys
from fractions import Fraction
from check_gap import gamma1
import sympy as sp
random.seed(int(sys.argv[1])); bad=0
for _ in range(int(sys.argv[2])):
    n=random.randint(2,5)
    W=[random.randint(1,5) for _ in range(n)]
    Bh=[[random.randint(0,1) for _ in range(n)] for _ in range(n)]
    M=sp.Matrix(Bh); d=M.det()
    if d==0: continue
    G=M*sp.diag(*W)*M.T; A=G.adjugate()
    best=max(sum(A[i,j] for i in S for j in S) for r in range(1,n+1) for S in itertools.combinations(range(n),r))
    gform=sp.Rational(G.det())/best
    X=np.vstack([np.zeros(n),np.array(Bh)*np.array(W)])
    D=np.abs(X[:,None,:]-X[None,:,:]).sum(2)
    g=gamma1(D)
    ok=abs(g-float(gform))<1e-5
    bad+= not ok
    print(n,W,d,float(gform),round(g,6),best,"OK" if ok else "MISMATCH",flush=True)
print("bad",bad)
