import numpy as np
rng=np.random.default_rng(1)
for trial in range(5):
    p,K=5,3
    A=rng.random((p,K))*(rng.random((p,K))<0.7)
    A[:,0]+=1e-9*(A.sum(1)==0)
    A/=A.sum(1,keepdims=True)   # max-linear Z_j = max_k A_jk F_k, F unit Frechet
    F=1/rng.exponential(size=(400000,K))
    Z=(A[None]*F[:,None,:]).max(2)
    S=np.cov(np.log(Z).T)
    print(np.round(A,2).tolist(), np.linalg.eigvalsh(S).min())
