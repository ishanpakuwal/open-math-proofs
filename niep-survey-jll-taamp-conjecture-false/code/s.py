import numpy as np, itertools, sys
from math import comb
rng=np.random.default_rng(int(sys.argv[1])); n=int(sys.argv[2]); K=60
def esym(v):
    c=np.poly(v)  # x^n - e1 x^{n-1} + e2 ...
    return np.array([(-1)**k*c[k] for k in range(len(c))])  # e_0..e_n
def check(L):
    L=np.array(L,dtype=complex); rho=L.real.max()
    if np.any(np.abs(L)>rho+1e-12): return None
    s=[np.sum(L**k).real for k in range(0,K*4)]
    # JLL: s_k^m <= n^{m-1} s_{km} for k,m>=1 (with s_k>=0 needed? JLL stated for all k,m; requires s_k^m for odd m negative fine)
    for k in range(1,K):
        for m in range(2,K//1):
            if k*m>=4*K: break
            if s[k]**m > n**(m-1)*s[k*m]+1e-9*abs(s[k*m])+1e-12: return None
    c=np.poly(L).real; k1,k2,k3=c[1],c[2],c[3]
    if k1>0: return None
    if k2> (n-1)/(2*n)*k1**2+1e-12: return None
    if (n-1)*(n-4)/(2*(n-2)**2)*k1**2 < k2:
        b=(n-2)/n*(k1*k2+(n-1)/(3*n)*((k1**2-2*n*k2/(n-1))**1.5-k1**3))
    else:
        b=k1*k2-(n-1)*(n-3)/(3*(n-2)**2)*k1**3
    if k3>b+1e-12: return None
    mu=rho-L; e=esym(mu).real; cc=[e[k]/comb(n,k) for k in range(n+1)]
    viol=min(cc[k]**2-cc[k-1]*cc[k+1] for k in range(1,n))
    return viol
best=1e9
for it in range(int(sys.argv[3])):
    # random list: rho=1, rest: mixture of real and complex pairs
    L=[1.0]; 
    while len(L)<n:
        if n-len(L)>=2 and rng.random()<0.6:
            r=rng.random()**0.5; th=rng.random()*np.pi; z=r*np.exp(1j*th); L+= [z,np.conj(z)]
        else: L.append(rng.uniform(-1,1))
    v=check(L)
    if v is not None and v<best:
        best=v; print(it,v,np.round(L,5),flush=True)
print('best',best)
