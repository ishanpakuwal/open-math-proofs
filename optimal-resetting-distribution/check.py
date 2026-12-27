"""Numerical test of the optimal resetting distribution (Evans-Majumdar 1107.4225, Eq. 49).
alpha0 = 1. Target density proportional to exp(-2V). Minimise J(P)=int PT/p*, p*=(1/2)e^{-|.|}*P.
The minimiser on a grid is found by a multiplicative (EM type) iteration that knows nothing of the
predicted answer; it is compared with the predicted atoms and interval."""
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
def F(y,V): return quad(lambda t: np.exp(-2*(V(y+t)-V(y))+t),0,60,limit=400)[0]
def run(name,V,dV,d2V,L,n=361,it=20000):
    x=np.linspace(-L,L,n); dx=x[1]-x[0]
    PT=np.exp(-2*V(x)); PT/=PT.sum()*dx
    K=.5*np.exp(-abs(x[:,None]-x[None,:]))
    P=np.ones(n)/n
    def J(P): return (PT/(K@P)).sum()*dx
    for k in range(it):
        p=K@P; phi=K@(PT/p**2)*dx; P=P*np.sqrt(phi); P/=P.sum()
        if k%500==0 and phi.max()/((PT/p).sum()*dx)-1<1e-7: break
    y0=brentq(lambda y:dV(y)-1,0,50)
    f0=F(0,V); y1=brentq(lambda y:F(y,V)-1,0,y0) if f0>1 else 0
    def grid(mu): # predicted / candidate measure -> J computed on the same grid from exact p*
        return (PT/mu).sum()*dx
    g=lambda s:np.exp(-V(s))
    def pstar(y): # g inside, exponential outside, normalised to total mass 1
        q=np.where(abs(x)<=y,g(x),g(y)*np.exp(-(abs(x)-y)))
        m=2*quad(g,0,y)[0]+2*g(y); return q/m
    m=2*quad(g,0,y1)[0]+2*g(y1)
    atom=(g(y1)*(1-dV(y1)))/m if y1>0 else 1
    near=P[abs(x-y1)<.08].sum(); dens=quad(lambda s:g(s)*(1+d2V(s)-dV(s)**2),max(y1-.08,0),y1)[0]/m if y1>0 else 0
    delta=np.exp(-abs(x))/2
    print(f"{name}: F(0)={f0:.4f} y0={y0:.4f} y1={y1:.4f}\n  J numerical optimum {J(P):.6f} | predicted {grid(pstar(y1)):.6f} | paper's compact candidate {grid(pstar(y0)):.6f} | single point {grid(delta):.6f}")
    print(f"  mass near +y1: numerical {near:.4f}, predicted atom+density {atom+dens:.4f}; numerical mass outside |x|>y1+0.08: {P[abs(x)>y1+.08].sum():.2e}; residual {phi.max()/J(P)-1:.1e}")
for b in (.05,.2,.5,1.,2.):
    run(f"Gaussian V={b}x^2",lambda x,b=b:b*x*x,lambda x,b=b:2*b*x,lambda x,b=b:2*b+0*x,min(12,4/np.sqrt(b)))
run("Quartic V=x^4/10",lambda x:x**4/10,lambda x:.4*x**3,lambda x:1.2*x*x,4.)
