import numpy as np
A=np.logspace(-3,5,3000)
def worst(coef,M=400):
    w=(1,None)
    for m in range(4,M,2):
        k=m//2; x=np.pi*np.arange(1,k)/k; q=sum(c*np.sin((r+1)*x) for r,c in enumerate(coef))
        F=((A[:,None]*q*np.sin(x)-np.cos(x))/(1+(A[:,None]*q)**2)).sum(1)
        if F.min()<w[0]: w=(F.min(),m,A[F.argmin()])
    return w
print("TamWebb",worst([0.79926643,-0.18941314,0.02651995]))
from math import factorial as f
for p in [2,3,4,6,10]:
    print("std",p,worst([2*(-1)**(j+1)*f(p)**2/(j*f(p-j)*f(p+j)) for j in range(1,p+1)]))
