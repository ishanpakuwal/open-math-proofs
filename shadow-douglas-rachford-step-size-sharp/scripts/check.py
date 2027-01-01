import numpy as np
from scipy.optimize import brentq
R=np.array([[0.,1.],[-1.,0.]])   # skew, norm 1, eigenvalues ±i
def example(lam):
    g=lambda t: lam/t+lam*t-lam**2-(lam**2/t**2+t**2-2*lam*t+lam**2)
    t=brentq(g,1.0+1e-12,10)
    D=lam**2/t**2+(t-lam)**2
    s=-(lam**2/t-(t-lam))/D
    return t,s
for lam in [0.34,0.4,0.45,0.49,0.6,0.9]:
    t,s=example(lam)
    # eigen -i of R?  R v = -i v for v=(1, -i)? check sign by using both signs of s
    for sgn in [1,-1]:
        A=sgn*(s/lam)*R   # lam*A has eigenvalue -i*s on the same eigvec where R=-i ... test both
        B=R
        J=np.linalg.inv(np.eye(2)+lam*A)
        x_prev=np.array([1.,0.3]); x=np.array([0.2,1.])
        for k in range(400):
            x,x_prev = J@(x-lam*B@x) - lam*(B@x-B@x_prev), x
        print(lam,round(t,5),round(s,5),sgn,np.linalg.norm(x), t**400)
