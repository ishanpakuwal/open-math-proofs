import sympy as sp, numpy as np
from scipy import integrate
x,y,u=sp.symbols('x y u',real=True)
nu=sp.Integer(2); d=sp.Integer(1)
Q=1+x**2+y**2+2*x**2*y**2+d*x*y
B=1+2*x**2; mu=-d*x/(2*B); D=1+x**2-d**2*x**2/(4*B)
print('Q decomposition ok:',sp.simplify(Q-(B*(y-mu)**2+D))==0)
sig2=sp.simplify(D/B); print('sigma^2(x) =',sig2, ' mu(x) =',sp.simplify(mu))
# conditional of u=(y-mu)/sigma given x: density ∝ (1+u^2)^-nu, free of x
print('Q in terms of u:',sp.simplify((Q.subs(y,mu+sp.sqrt(sig2)*u))/D))
# joint normalising constant and skewness of score components
p=lambda X,Y:(1+X*X+Y*Y+2*X*X*Y*Y+X*Y)**-2.0
dx=sp.lambdify((x,y),sp.diff(-nu*sp.log(Q),x)); dy=sp.lambdify((x,y),sp.diff(-nu*sp.log(Q),y))
Z=integrate.dblquad(lambda Y,X:p(X,Y),-np.inf,np.inf,-np.inf,np.inf)[0]
for name,g in (('x',dx),('y',dy)):
    v=integrate.dblquad(lambda Y,X:g(X,Y)**3*p(X,Y)/Z,-np.inf,np.inf,-np.inf,np.inf)[0]
    print('E[(d_%s log p)^3] ='%name, v)
sig=sp.sqrt(sig2); px=sig*D**-2
A=sp.diff(sp.log(px),x)-sp.diff(sig,x)/sig; Bf=-sp.diff(mu,x)/sig; C1=sp.diff(sig,x)/sig**2; C2=-sp.diff(sig,x)/sig
s=sp.diff(sp.log((1+u**2)**-2),u)
fA,fB,fC1,fC2,fpx=[sp.lambdify(x,e) for e in (A,Bf,C1,C2,px)]
fs=sp.lambdify(u,s)
Zx=integrate.quad(fpx,-np.inf,np.inf)[0]; pn=lambda U:(1+U*U)**-2/(np.pi/2)
for nm,fC in (('stated C=sigma\'/sigma^2',fC1),('C=-sigma\'/sigma',fC2)):
    I=integrate.dblquad(lambda U,X:((fA(X)+fC(X)*U*fs(U))**3+3*(fB(X)*fs(U))**2*(fA(X)+fC(X)*U*fs(U)))*pn(U)*fpx(X)/Zx,-np.inf,np.inf,-np.inf,np.inf)[0]
    print('Assumption integral,',nm,':',I)
