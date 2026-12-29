import numpy as np, sys
from k import K
from itertools import combinations
N=int(sys.argv[1]); m=float(sys.argv[2]); a=(N-1)/N
xs=np.linspace(0,7,701); Ks=np.array([K(x,a,m) for x in xs])
Kf=lambda x: np.interp(x,xs,Ks)
# Jacobi: orthonormal B (N x N), first row 1/sqrt N
M=np.eye(N); M[:,0]=1; Q,_=np.linalg.qr(M); B=Q.T; B[0]=abs(B[0])
b=B[1:]   # (N-1) x N, columns b_i
rng=np.random.default_rng(0); S=2_000_000
rho=rng.normal(scale=np.sqrt(0.5),size=(S,N-1,3))
def proj(w): w=w/np.linalg.norm(w); return np.linalg.norm(np.einsum('k,skd->sd',w,rho),axis=1)
Wv=sum(Kf(proj(b[:,i])) for i in range(N)) - (2/(N-1))*sum(Kf(proj(b[:,i]-b[:,j])) for i,j in combinations(range(N),2))
print(N,m,'mean W',Wv.mean(),'+-',Wv.std()/np.sqrt(S),' mean |W|',abs(Wv).mean())
