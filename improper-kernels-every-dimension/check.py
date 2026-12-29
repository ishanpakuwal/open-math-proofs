# Numerical sanity check: smallest eigenvalue of P K P (P = projection off constants), random points.
import numpy as np
from math import erf, pi
rng=np.random.default_rng(1)
smooth=lambda r:-r*np.tanh(r)
gw=np.vectorize(lambda r:-((2/pi)**.5*np.exp(-r*r/2)+r*erf(r/2**.5)))
mw=lambda r:-2*(r+np.exp(-r))
bad=lambda r:-r**3   # control: not CPD
for name,F in (("smooth",smooth),("gauss",gw),("matern1/2",mw),("control -r^3",bad)):
    m=9
    for d in (1,2,3,10,50,200):
        for s in (.3,1,3):
            X=rng.normal(size=(40,d))*s/d**.5
            R=np.sqrt(((X[:,None]-X[None])**2).sum(-1)); P=np.eye(40)-1/40
            m=min(m,np.linalg.eigvalsh(P@F(R)@P)[0])
    print(name,m)
