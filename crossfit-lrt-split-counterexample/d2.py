# d=2: E diam^2 (sqrt(n)-scaled units) via boundary tracing + Gauss-Laguerre over W~chi2_2 (W=2E, E~Exp(1))
import numpy as np
from scipy.optimize import brentq
xs,ws=np.polynomial.laguerre.laggauss(40)
def diam(p,s,c):
    ctr=np.array([s/2,0.])
    h=lambda u: np.exp(p/2*(u@u-s*s))+np.exp((1-p)/2*((u[0]-s)**2+u[1]**2-s*s))-c
    pts=[]
    for t in np.linspace(0,np.pi,181):
        v=np.array([np.cos(t),np.sin(t)]); f=lambda r: h(ctr+r*v)
        hi=1.
        while f(hi)<0: hi*=2
        r=brentq(f,0,hi); pts.append(ctr+r*v)
    P=np.array(pts); P=np.vstack([P,P*[1,-1]])
    D=((P[:,None,:]-P[None,:,:])**2).sum(-1); return D.max()
def F(p,alpha):
    c=2/alpha
    return sum(w*diam(p,np.sqrt(2*x/(p*(1-p))),c) for x,w in zip(xs,ws))
for alpha in (0.001,0.01,0.1):
    print(alpha,[round(F(p,alpha),3) for p in (0.2,0.3,0.4,0.5)],flush=True)
