import numpy as np, itertools, sys
from s import algdim
n=int(sys.argv[1]); vals=np.array([int(v) for v in sys.argv[2].split(',')],float)
pos=[(i,j) for i in range(n) for j in range(i+1,n)]
L=[]
for d in itertools.product([0,1],repeat=n):
    O=np.array(list(itertools.product(vals,repeat=len(pos))))
    M=np.zeros((len(O),n,n)); 
    for i in range(n): M[:,i,i]=d[i]
    for c,(i,j) in enumerate(pos): M[:,i,j]=O[:,c]
    ok=np.abs(M@M-M).max(axis=(1,2))<1e-9
    L.append(M[ok])
I=np.concatenate(L); N=len(I); print(N,flush=True)
best=0
for a in range(N):
    E=I[a]
    FE=I@E; EF=E@I
    ok=(FE>=-1e-9).all(axis=(1,2)) & ((EF-FE)>=-1e-9).all(axis=(1,2)) & (np.abs(EF-FE).sum(axis=(1,2))>0)
    for b in np.nonzero(ok)[0]:
        d=algdim(E,I[b])
        if d>best: best=d; print(best,E.tolist(),I[b].tolist(),flush=True)
print('best',best)
