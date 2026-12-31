from kernel_shifts import *
import numpy as np, sympy as sp
bad=0;cnt=0
for n in range(4,151,2):
  for k in range(1,n-1):
    cs,r,s=cycles(n,k); N=len(cs)
    if N<3: continue
    cs=sorted(cs,key=lambda c:c[0]); u=vec(n,k,cs[0],r)[:n-N+1]
    rho=np.correlate(u,u,'full'); c0=len(u)-1
    vals=set(rho[c0+1:c0+N].tolist()); cnt+=1
    if len(vals)!=1: bad+=1; print('BAD',n,k,N,rho[c0:c0+N+2])
print('cases',cnt,'bad',bad)
c,d=sp.symbols('c d')
for N in [2,4,6,8]:
  M=sp.Matrix(N,N,lambda i,j: c*sp.sign(j-i)-d*(j-i))
  print(N,sp.factor(M.det()))
