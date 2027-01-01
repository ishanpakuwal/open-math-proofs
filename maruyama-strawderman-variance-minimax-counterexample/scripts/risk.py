import numpy as np, sys
from scipy import integrate, stats, interpolate
def phia_fn(a,n,p):
    Rs=np.linspace(0,0.9999,4000)
    def ph(R):
        f1=lambda t: t**(p/2-a/2-1)*(1-t)**(a/2-1)*(1-R*t)**((n-p-a-1)/2)
        f2=lambda t: t**(p/2-a/2-1)*(1-t)**(a/2-1)*(1-R*t)**((n-p-a+1)/2)
        return (n-p-1)/(n-a-1)*integrate.quad(f1,0,1,limit=200)[0]/integrate.quad(f2,0,1,limit=200)[0]
    vals=np.array([ph(R) for R in Rs])
    return interpolate.interp1d(Rs,vals,bounds_error=False,fill_value=(vals[0],vals[-1]))
def risk_diff(phi,n,p,xi,N=400000,seed=0):
    rng=np.random.default_rng(seed)
    k=n-p-1
    S=rng.chisquare(k,N); T=rng.noncentral_chisquare(p,xi,N) if xi>0 else rng.chisquare(p,N)
    f=phi(T/(T+S))
    d=(f-1)*S/k-np.log(f)
    return d.mean(), d.std()/np.sqrt(N)
n,p,a=[float(x) for x in sys.argv[1:4]]
phi=phia_fn(a,n,p)
for xi in [0,0.5,1,2,4,8,16,32,64]:
    m,se=risk_diff(phi,n,p,xi)
    print(xi, round(m,6), round(se,6), flush=True)
