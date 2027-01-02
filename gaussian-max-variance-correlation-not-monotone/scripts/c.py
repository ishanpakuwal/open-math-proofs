import numpy as np
rng=np.random.default_rng(0)
# conjectured covariance inequality: Cov(log S_N(Z), p_i p_j (Z)) <= 0, Z nonneg correlated
def cov(S,beta,i,j,n=4_000_000):
    L=np.linalg.cholesky(S); Z=rng.standard_normal((n,S.shape[0]))@L.T*beta
    m=Z.max(1,keepdims=True); E=np.exp(Z-m); s=E.sum(1); lS=np.log(s)+m[:,0]; p=E/s[:,None]
    f=p[:,i]*p[:,j]; return np.cov(lS,f)[0,1], np.std(lS)*np.std(f)/np.sqrt(n)
for r in [0.0,0.5,0.9,0.99]:
    S=np.array([[1,r,0],[r,1,0],[0,0,1.]])
    for b in [0.5,1,3]:
        print(r,b,cov(S,b,0,1))
