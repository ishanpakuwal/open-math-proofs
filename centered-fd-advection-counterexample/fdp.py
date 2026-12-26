import numpy as np
from math import factorial as f
def psi(x,p): return sum(2*(-1)**(j+1)*f(p)**2/(j*f(p-j)*f(p+j))*np.sin(j*x) for j in range(1,p+1))
A=np.logspace(-3,5,3000)
for p in range(1,13):
    worst=(1e9,)
    for m in range(4,160,2):
        k=m//2; x=np.pi*np.arange(1,k)/k; ps=psi(x,p)
        F=((A[:,None]*ps*np.sin(x)-np.cos(x))/(1+(A[:,None]*ps)**2)).sum(1)
        r=F*A  # scale-free-ish
        i=r.argmin(); worst=min(worst,(r[i],m,A[i]))
    print(p,worst)
