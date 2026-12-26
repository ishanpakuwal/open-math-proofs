import numpy as np
from scipy.optimize import brentq
from scipy.stats import chi2
from scipy.integrate import quad
def length(p,s,c):
    h=lambda x: np.exp(p/2*(x*x-s*s))+np.exp((1-p)/2*((x-s)**2-s*s))-c
    # minimizer between 0 and s; h convex
    from scipy.optimize import minimize_scalar
    m=minimize_scalar(h,bounds=(min(0,s)-1,max(0,s)+1),method='bounded').x
    lo=m-1
    while h(lo)<0: lo=m-2*(m-lo)
    hi=m+1
    while h(hi)<0: hi=m+2*(hi-m)
    return brentq(h,lo,m)-0 , brentq(h,m,hi)
def F(p,alpha,d=1):
    c=2/alpha
    def integrand(w):
        s=np.sqrt(w/(p*(1-p)))
        a,b=length(p,s,c); return (b-a)**2*chi2.pdf(w,d)
    return quad(integrand,0,60,limit=200)[0]
for alpha in (0.001,0.005,0.01,0.02,0.05,0.1,0.3,0.6,0.9):
    print(alpha,[round(F(p,alpha),5) for p in (0.1,0.2,0.3,0.4,0.45,0.5)])
print('alpha=0.001, d=1, n=10 (theta units):',[(k,round(F(k/10,0.001)/10,4)) for k in (1,2,3,4,5)])
