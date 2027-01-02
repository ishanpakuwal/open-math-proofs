import numpy as np
# Schur multiplier norm lower bound via alternating maximisation of ||M∘R|| over ||R||<=1
def mnorm(M,iters=300,seed=0):
  rng=np.random.default_rng(seed); best=0
  n,m=M.shape
  # start from Toeplitz Hilbert sign pattern
  I=np.arange(n)[:,None]; J=np.arange(m)[None,:]
  R=1/(I-J+0.5)
  for it in range(iters):
    R/=np.linalg.norm(R,2)
    G=M*R; U,s,Vt=np.linalg.svd(G); best=max(best,s[0])
    # gradient of sigma_max(M∘R) wrt R is M∘(u v^T); project back by taking polar factor of R + step*grad
    g=M*np.outer(U[:,0],Vt[0])
    R=R+0.5*g/np.linalg.norm(g,2)
  return best
for h in [1.0,2.0,3.0]:
  for k in [8,16,32,64,128,256]:
    s=h*np.arange(k); t=s+h/2
    M=np.exp(s)[None,:]/(np.exp(s)[None,:]+np.exp(t)[:,None]) if h*k<600 else 1/(1+np.exp(np.subtract.outer(t,s)))
    print(h,k,round(mnorm(M),4),flush=True)
