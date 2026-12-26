# Independent Monte Carlo from raw data: n=10, d=1, alpha=0.01; set computed on a fine grid of theta
import numpy as np
rng=np.random.default_rng(1)
n=10; alpha=0.001; R=200000
def diam2(Y,n0):
    Y0=Y[:n0]; Y1=Y[n0:]
    def logL(Z,t): return -0.5*((Z[:,None]-t[None,:])**2).sum(0)
    m0,m1=Y0.mean(),Y1.mean()
    # statistic T(theta) = [L0(m1)/L0(theta) + L1(m0)/L1(theta)]/2
    lo=min(m0,m1)-8; hi=max(m0,m1)+8
    t=np.linspace(lo,hi,4001)
    T=0.5*(np.exp(logL(Y0,np.array([m1]))-logL(Y0,t))+np.exp(logL(Y1,np.array([m0]))-logL(Y1,t)))
    inside=t[T<1/alpha]
    return (inside.max()-inside.min())**2
for n0 in (3,4,5):
    rng=np.random.default_rng(7)
    v=[diam2(rng.standard_normal(n),n0) for _ in range(20000)]
    v=np.array(v); print(n0, v.mean(), v.std()/np.sqrt(len(v)))
