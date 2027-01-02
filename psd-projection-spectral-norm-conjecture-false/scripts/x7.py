import numpy as np, cvxpy as cp
n=7
T=np.tril(np.ones((n,n)))   # T[j,i]=1 iff i<=j  (rows j neg, cols i pos)
# maximize ||T∘X|| over ||X||<=1: alternating with best rank-one: max_{u,v} u^T (T∘X) v ; for fixed u,v max over X: nuclear-dual => X = polar of T∘(u v^T)... use iterations
bb=0
rng=np.random.default_rng(1)
for sd in range(300):
  u=rng.normal(size=n); v=rng.normal(size=n)
  for it in range(300):
    G=T*np.outer(u,v); U,s,Vt=np.linalg.svd(G); X=U@Vt   # argmax <X,G>, ||X||<=1
    Y=T*X; U2,s2,V2=np.linalg.svd(Y); u,v=U2[:,0],V2[0]
  if s2[0]>bb: bb=s2[0]; bX=X.copy(); bu=u; bv=v
print(bb); np.save('X7.npy',bX); np.save('u7.npy',bu); np.save('v7.npy',bv)
