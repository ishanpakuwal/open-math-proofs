import numpy as np
def Xv(t,U,eps,N):
    n=np.arange(1,N+1)[:,None]
    return eps*np.clip(1-2.0**n*np.abs(t-U[None,:]),0,None).sum(0)
g,w=np.polynomial.legendre.leggauss(8)
def E(s,t,eps,N,beta):
    bps={0.0,1.0}
    for n in range(1,N+1):
        for c in (s,t):
            for x in (c-2.0**-n,c,c+2.0**-n):
                if 0<x<1: bps.add(x)
    b=np.array(sorted(bps)); tot=0
    a0=b[:-1]; a1=b[1:]
    U=((a1-a0)[:,None]*(g[None,:]+1)/2+a0[:,None]).ravel()
    W=((a1-a0)[:,None]*w[None,:]/2).ravel()
    return np.sum(W*np.abs(Xv(t,U,eps,N)-Xv(s,U,eps,N))**beta)
for beta in [1.5,2,4]:
  for eps in [0.2,0.05,0.02,0.01]:
    N=int(np.ceil(1/eps)); worst=0
    for h in [0.3,0.1,1e-2,1e-3,1e-5,1e-8]:
        for s in [0.0,0.13,0.5,0.77,1-h]:
            worst=max(worst,E(s,s+h,eps,N,beta)/h)
    print(beta,eps,"B/eps^beta",round(worst/eps**beta,3))
