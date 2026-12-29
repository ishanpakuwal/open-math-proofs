import numpy as np
from scipy.integrate import quad
from math import sqrt,pi,comb
def K(x,a,m):
    # [sqrt(a P^2+m^2) e^{-X^2/2}]/e^{-X^2/2} at |X|=x in 3D
    f=lambda s:(1-np.exp(-s*m*m)*(1+2*s*a)**-1.5*np.exp(x*x*s*a/(1+2*s*a)))*s**-1.5
    return (quad(f,0,1,limit=200)[0]+quad(f,1,np.inf,limit=200)[0])/(2*sqrt(pi))
def W(t,N,m):
    a=(N-1)/N
    return K(t,a,m)+(N-1)*K(t/(N-1),a,m)-(2/(N-1))*((N-1)*K(t*sqrt(N/(2*(N-1))),a,m)+comb(N-1,2)*K(0,a,m))
if __name__=='__main__':
  for N in [2,3,4,5]:
    for m in [0,1]:
        print(N,m,[round(W(t,N,m),4) for t in [0,1,2,3,4,5]])
  # check K(0) for m=0 vs exact: <|p|> sqrt(a) for gaussian: E|P| = 2 sqrt(2/pi)... K(0) is not expectation; skip
