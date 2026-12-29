import numpy as np
rng=np.random.default_rng(0)
def test(d,alpha,rho=0.2,M=20000):
    c=np.zeros(d); c[0]=3
    A=[c+s*np.eye(d)[i] for i in range(d) for s in (1,-1)]
    # x-space: s0=0, s_j=a_j/|a_j|^2, psi_j=|a_j|^-alpha, psi0=1, N=0
    S=[a/np.dot(a,a) for a in A]; psi=[np.linalg.norm(a)**-alpha for a in A]
    def sinr(x): return np.linalg.norm(x)**-alpha/sum(p*np.linalg.norm(x-s)**-alpha for p,s in zip(psi,S))
    p=c/np.dot(c,c)
    # strict local min test: random points near p in x-space
    vals=[]
    for r in [1e-2,3e-3,1e-3]:
        for _ in range(M//3):
            u=rng.normal(size=d); u/=np.linalg.norm(u)
            vals.append(sinr(p+r*u)-sinr(p))
    return 1/sinr(p), min(vals)
for d,a in [(5,2),(4,2),(3,2),(3,0.5),(6,3),(6,4.5),(2,1)]:
    print(d,a,test(d,a))
# Lemma 3.3 check: average of |x-s|^-2 over sphere radius r center 0, s at distance D
def avg(d,D,r,M=400000):
    u=rng.normal(size=(M,d)); u/=np.linalg.norm(u,axis=1)[:,None]; s=np.zeros(d); s[0]=D
    return np.mean(1/np.sum((r*u-s)**2,axis=1))
for d in [2,3,4,5]: print('d',d,avg(d,2,1),1/(4-1))
