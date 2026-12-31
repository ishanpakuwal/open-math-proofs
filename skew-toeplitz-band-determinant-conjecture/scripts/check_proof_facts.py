# check F1, F2' and lemma pieces from the polynomial definitions only (no cycles), even n<=160
import numpy as np, sympy as sp
def kernel_basis(n,k):
    A=np.zeros((n,n),dtype=np.int64)
    for i in range(n):
        for j in range(n):
            d=j-i
            if 0<d<=k: A[i,j]=1
            elif 0<-d<=k: A[i,j]=-1
    M=sp.Matrix(A); return [list(map(int,v)) for v in M.nullspace()] if False else M
bad=0
from kernel_shifts import cycles, vec
for n in range(4,161,2):
  for k in range(1,n-1):
    cs,r,s=cycles(n,k); N=len(cs)
    if N<2: continue
    cs=sorted(cs,key=lambda c:c[0]); u=list(vec(n,k,cs[0],r)); L=n-N+1
    # low part a0 of Phi*u0
    P=np.convolve(np.ones(k,dtype=np.int64),np.r_[1,np.zeros(k,dtype=np.int64),-1])
    Fu=np.convolve(np.r_[0,u],P)
    a0=Fu[1:k+1]
    assert not Fu[k+1:n+k+1].any()
    supp=[x for x in range(k) if a0[x]]
    if max(supp)>k-N: bad+=1
    if any((x+t) in supp for x in supp for t in range(1,N)): bad+=1
    e=lambda j: a0[(j-1)%k]-(a0[(j-2)%(k+1)] if (j-2)%(k+1)<k else 0)
    if any(e(j)!=0 for j in range(-k,1)) or any(e(j)!=0 for j in range(L+1,L+N+k)): bad+=1
    if any(e(j)!=u[j-1] for j in range(1,L+1)): bad+=1
print('bad',bad)
