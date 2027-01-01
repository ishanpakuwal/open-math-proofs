import numpy as np
rng=np.random.default_rng(1)
# h = f + g, f(x)=log(1+exp(-a.x)) + 0.5*(b.x)^2 ; g = indicator of halfspace c.x<=1 (prox = projection)
d=3; a=rng.normal(size=d); b=rng.normal(size=d); c=rng.normal(size=d)
L=0.25*a@a + b@b
def f(x): return np.logaddexp(0,-a@x)+0.5*(b@x)**2
def gf(x): return -a/(1+np.exp(a@x)) + (b@x)*b
def proj(x): 
    t=c@x-1
    return x if t<=0 else x-t*c/(c@c)
gam=1/L
def T(y): return proj(y-gam*gf(y))
# tau: bursts: constant then slope-1/2 growth, random
N=20000; tau=[1.0]
for n in range(N+2):
    t=tau[-1]; hi=(1+np.sqrt(1+4*t*t))/2
    tau.append(t if rng.random()<0.7 else t+rng.random()*(hi-t))
x0=rng.normal(size=d); z=proj(rng.normal(size=d)*3)
xprev=x0; y=x0; xs=[x0]; viol=0
x=T(y); xs.append(x)
for n in range(1,N):
    al=(tau[n]-1)/tau[n+1]
    y=x+al*(x-xprev); xn=T(y)
    w=xprev+tau[n]*(x-xprev); wn=x+tau[n+1]*(xn-x)
    lhs=tau[n+1]**2*(f(xn)-f(z))+np.sum((wn-z)**2)/(2*gam)
    rhs=(tau[n+1]**2-tau[n+1])*(f(x)-f(z))+np.sum((w-z)**2)/(2*gam)
    if lhs>rhs+1e-7*max(1,abs(rhs)): viol+=1
    xprev,x=x,xn; xs.append(x)
vals=[f(v) for v in xs]
print("violations",viol,"tau_N",tau[N],"h last",vals[-1],min(vals))
