from mpmath import mp, quad, mpf, exp, inf
mp.dps=20
import sys
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from d0 import phi
def direct(a,n,p,S,T):
    k=n-p-1
    dens=lambda w,g: w**((n-1)/2-1)*g**((p-a)/2-1)*(w+g)**(-p/2)*exp(-w*S/2-(w*g/(w+g))*T/2)
    Z=quad(lambda w: quad(lambda g: dens(w,g),[0,1,10,inf]),[0,1,10,inf])
    M=quad(lambda w: w*quad(lambda g: dens(w,g),[0,1,10,inf]),[0,1,10,inf])
    return (1/(M/Z))/(S/k)
n,p,a=mpf(12),mpf(10),mpf(6)
for S,T in [(1,1),(1,3),(2,0.5)]:
    S=mpf(S);T=mpf(T); R=T/(T+S)
    print(float(R), direct(a,n,p,S,T), phi(a,n,p,R))
