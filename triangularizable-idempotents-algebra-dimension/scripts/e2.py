import numpy as np, itertools, sys
from s import algdim
n=int(sys.argv[1]); vals=[int(v) for v in sys.argv[2].split(',')]
pos=[(i,j) for i in range(n) for j in range(i+1,n)]
idem=[]
for d in itertools.product([0,1],repeat=n):
    for o in itertools.product(vals,repeat=len(pos)):
        M=np.diag(d).astype(float)
        for (i,j),v in zip(pos,o): M[i,j]=v
        if np.allclose(M@M,M): idem.append(M)
I=np.array(idem); print(len(I),flush=True)
best=0
FEall=np.einsum('aij,bjk->abik',I,I)  # [a,b] = I[a]@I[b]
N=len(I)
for a in range(N):
    FE=FEall[:,a]      # F@E with F=I[b], E=I[a]
    EF=FEall[a,:]
    ok=(FE>=-1e-9).all(axis=(1,2)) & ((EF-FE)>=-1e-9).all(axis=(1,2)) & (np.abs(EF-FE).sum(axis=(1,2))>0)
    for b in np.nonzero(ok)[0]:
        d=algdim(I[a],I[b])
        if d>best: best=d; print(best,I[a].tolist(),I[b].tolist(),flush=True)
print('best',best)
