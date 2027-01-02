import numpy as np, itertools, sys
sys.path.insert(0,'/home/user/w/idem')
from s import algdim
n=int(sys.argv[1]); vals=[int(v) for v in sys.argv[2].split(',')]
pos=[(i,j) for i in range(n) for j in range(i+1,n)]
idem=[]
for d in itertools.product([0,1],repeat=n):
    for o in itertools.product(vals,repeat=len(pos)):
        M=np.diag(d).astype(float)
        for (i,j),v in zip(pos,o): M[i,j]=v
        if np.allclose(M@M,M): idem.append(M)
print(len(idem))
best=0;ex=None
for E in idem:
    for F in idem:
        FE=F@E; C=E@F-FE
        if (FE>=-1e-9).all() and (C>=-1e-9).all() and C.any():
            d=algdim(E,F)
            if d>best: best=d;ex=(E,F); print(best,flush=True)
print(best); print(ex)
