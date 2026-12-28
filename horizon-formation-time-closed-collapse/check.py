"""Numerical check of the counterexample to the k = 1 horizon formation time conjecture.
Units: ADM mass M = 1. Quadrature after R = 1/(1/Rm + s^2), which removes the endpoint singularity."""
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
def th(x): # smooth step
    e=lambda z: np.exp(-1/z) if z>0 else 0.0
    return e(x)/(e(x)+e(1-x))
qf=lambda y:2*th(y-2)*y/(1+y*y)
Q=lambda x: quad(qf,2,min(x,3))[0]+(np.log((1+x*x)/10) if x>3 else 0) if x>2 else 0.0
g=lambda x: np.exp(-Q(x))
S=2+quad(g,2,3)[0]+quad(lambda x:np.exp(-Q(3))*10/(1+x*x),3,np.inf)[0]
t=brentq(lambda t:2*t*np.arctan(t)-1,.1,1)
print('t =',t,' H(inf) =',S)
def run(F,Rp,Rm):
    fm=F(Rm); sm=np.sqrt(1/Rp-1/Rm)
    c=quad(lambda s:(lambda R:np.sqrt(fm/(fm-F(R)))/R*2*s*R*R)(1/(1/Rm+s*s)),1e-7,sm)[0]
    T=quad(lambda s:(lambda R:1/np.sqrt(fm-F(R))*2*s*R*R)(1/(1/Rm+s*s)),1e-7,sm)[0]
    return c,T
print('Schwarzschild: critical integral, formation time / M =',run(lambda R:1-2/R,2,2*(1+t*t)), ' R_max/M =',2*(1+t*t))
for d in (.9,.5,.1,.01,1e-4):
    a=1/(d/2+(1-d)/2*S)
    m=lambda r:a*(d/2+(1-d)/2*(r/a if r<=2*a else 2+quad(g,2,r/a)[0]))
    c,T=run(lambda R:1-2*m(R)/R,a,a*(1+t*t))
    print(f'd={d}: horizon {a:.4f}, R_max {a*(1+t*t):.4f}, critical integral {c:.6f}, formation time {T:.4f}')
