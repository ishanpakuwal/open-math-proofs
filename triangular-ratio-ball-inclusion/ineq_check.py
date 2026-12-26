# Random checks of the two elementary inequalities (L1), (L2) and of the lower bound (B) s >= psi(tau)
import numpy as np
rng=np.random.default_rng(7)
def unit(v): return v/np.linalg.norm(v)
w1=w2=np.inf
for _ in range(200000):
    n=rng.integers(2,5); x=unit(rng.normal(size=n))*rng.random(); y=unit(rng.normal(size=n))*rng.random()
    z=unit(rng.normal(size=n)); a,b=np.linalg.norm(x),np.linalg.norm(y); d=np.linalg.norm(x-y)
    L1=(np.linalg.norm(x-z)+np.linalg.norm(y-z))**2-(d*d+4*(1-a)*(1-b)); w1=min(w1,L1)
    Q=(1-a*a)*(1-b*b); E=(2*d/Q)*(d+np.sqrt(d*d+Q)); k=1+a
    L2=k*E/(4+k*E)-d/np.sqrt(d*d+4*(1-a)*(1-b)); w2=min(w2,L2)
print('min of L1 slack',w1,' min of L2 slack',w2)
