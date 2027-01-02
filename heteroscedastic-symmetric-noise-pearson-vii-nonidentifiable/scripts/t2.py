import sympy as sp, numpy as np
from scipy import integrate
x,y,u=sp.symbols('x y u',real=True)
a,e=sp.Rational(1,2),sp.Rational(1,4)
Q=1+a*x+x**2+y**2+2*x**2*y**2+x*y+e*x**2*y
B=sp.expand(Q).coeff(y,2); b1=sp.expand(Q).coeff(y,1); c0=sp.expand(Q).coeff(y,0)
mu=-b1/(2*B); D=c0-b1**2/(4*B); sig=sp.sqrt(D/B)
print('B',B,'b1',b1,'c0',c0)
px=sig*D**-2
A=sp.diff(sp.log(px),x)-sp.diff(sig,x)/sig; Bf=-sp.diff(mu,x)/sig; C1=sp.diff(sig,x)/sig**2; C2=-sp.diff(sig,x)/sig
s=sp.diff(sp.log((1+u**2)**-2),u)
fA,fB,fC1,fC2,fpx,fD=[sp.lambdify(x,ex) for ex in (A,Bf,C1,C2,px,D)]
xs=np.linspace(-50,50,20001); print('min D',min(fD(xs)))
fs=sp.lambdify(u,s)
Zx=integrate.quad(fpx,-np.inf,np.inf)[0]; pn=lambda U:(1+U*U)**-2/(np.pi/2)
for nm,fC in (("stated C=sigma'/sigma^2",fC1),("C=-sigma'/sigma",fC2)):
    I=integrate.dblquad(lambda U,X:((fA(X)+fC(X)*U*fs(U))**3+3*(fB(X)*fs(U))**2*(fA(X)+fC(X)*U*fs(U)))*pn(U)*fpx(X)/Zx,-np.inf,np.inf,-np.inf,np.inf)[0]
    print('Assumption integral,',nm,':',I)
dx=sp.lambdify((x,y),sp.diff(-2*sp.log(Q),x)); dy=sp.lambdify((x,y),sp.diff(-2*sp.log(Q),y)); pj=sp.lambdify((x,y),Q**-2)
Z=integrate.dblquad(lambda Y,X:pj(X,Y),-np.inf,np.inf,-np.inf,np.inf)[0]
for nm,g in (('x',dx),('y',dy)):
    print('E[(d_%s log p)^3] ='%nm, integrate.dblquad(lambda Y,X:g(X,Y)**3*pj(X,Y)/Z,-np.inf,np.inf,-np.inf,np.inf)[0])
