import numpy as np, itertools
from fractions import Fraction as F
import sympy as sp
X=np.load('X7.npy'); n=7; K=100
p=[K**(2*(n-1-i)+1) for i in range(n)]; q=[K**(2*(n-1-j)) for j in range(n)]
Mf=np.array([[p[i]/(p[i]+q[j]) for i in range(n)] for j in range(n)])
best=None
for signs in itertools.product([1,-1],repeat=n):
  D=np.diag(signs); Xd=X@D
  if np.min(np.abs(np.linalg.eigvals(Xd)+1))<0.2: continue
  S=np.linalg.solve(np.eye(n)+Xd,np.eye(n)-Xd)   # Cayley inverse: Xd=(I-S)(I+S)^-1  <=> S=(I+Xd)^-1 (I-Xd)
  S=(S-S.T)/2
  for den in [4,8,10,16,20]:
    Sr=sp.Matrix(n,n,lambda a,b: sp.Rational(round(S[a,b]*den),den))
    I=sp.eye(n); Xr=(I-Sr)*(I+Sr).inv()*sp.diag(*signs)
    Xn=np.array(Xr.evalf(),dtype=float)
    G=Mf*Xn; s=np.linalg.svd(G,compute_uv=False)[0]
    maxden=max(sp.fraction(e)[1] for e in Xr)
    if best is None or (s>1.43 and maxden<best[2]) : 
      if s>1.43: best=(s,den,maxden,signs,Xr); print(s,den,maxden,signs)
