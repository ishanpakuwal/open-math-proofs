# Symbolic and numerical checks for the photon sphere lower bound under the strong energy condition.
import sympy as sp
r,n=sp.symbols('r n',positive=True)
mu,rho,p,pT,dl=[sp.Function(s)(r) for s in ['mu','rho','p','pT','delta']]
# n-dimensional Einstein equations (Song-Fu-Cen 2601.01451 eqs 2.20-2.21) and conservation
dmu=(n-3)*(1-mu)/r-16*sp.pi*r*rho/(n-2)
ddl=-8*sp.pi*r*(rho+p)/((n-2)*mu)
dp=-(rho+p)*(dmu-2*ddl*mu)/(2*mu)-(n-2)*(p-pT)/r
def D(e):
    return sp.diff(e,r).subs({sp.Derivative(mu,r):dmu,sp.Derivative(dl,r):ddl,sp.Derivative(p,r):dp})
Phi=r**(n-3)*((n-3)*(1-mu)/2+8*sp.pi*r**2*p/(n-2))
K=sp.exp(-dl)*Phi; G=sp.exp(-2*dl)*Phi; phi2=sp.exp(-2*dl)*mu
S=(n-3)*rho+p+(n-2)*pT
print("K' = 8pi/(n-2) e^-delta r^(n-2) S :", sp.simplify(D(K)-8*sp.pi/(n-2)*sp.exp(-dl)*r**(n-2)*S)==0)
print("(e^-2delta mu)' = 2G/r^(n-2)      :", sp.simplify(D(phi2)-2*G/r**(n-2))==0)
T=-rho+p+(n-2)*pT
print("S = T + (n-2) rho                  :", sp.simplify(S-(T+(n-2)*rho))==0)
# 4D conservation used in PhotonSphereSEC.lean agrees with the n-dim one at n=4
dp4=(((3*mu-1-8*sp.pi*r**2*p)*(rho+p)+2*mu*(-rho+p+2*pT)-8*mu*p)/(2*mu*r))
print("4D conservation form agrees         :", sp.simplify(dp.subs(n,4)-dp4)==0)
# Tangherlini saturates: mu = 1-(rH/r)^(n-3), photon sphere at r^(n-3) = (n-1)/2 rH^(n-3)
rH=sp.symbols('rH',positive=True)
for nn in [4,5,6,7]:
    f=(1-(rH/r)**(nn-3))/r**2
    sol=sp.solve(sp.diff(f,r),r)
    print(" n=%d Tangherlini photon sphere / rH ="%nn, [sp.nsimplify(s/rH) for s in sol], " bound:", sp.Rational(nn-1,2)**sp.Rational(1,nn-3))
# Examples that violate the bound violate the strong energy condition (4D):
x=sp.symbols('x',positive=True)
Dd=x**2+3*x+4
rho8=3*(x**2+2*x-1)/(sp.pi*x**2*Dd**2); pT8=3*(x**3+3*x**2-3*x-7)/(sp.pi*x*Dd**3)
print("result-175 example (rho=-p): rho+p+2pT at r=rH:", sp.nsimplify(2*pT8.subs(x,1)), "< 0")
rhoY=sp.exp(-x/2)/(8*sp.pi*x); pTY=rhoY*(x/4-sp.Rational(1,2))
print("Yang-Lu WEC example (rho=-p): rho+p+2pT at r=rH:", sp.N(2*pTY.subs(x,1)), "< 0")
# Reissner-Nordstrom (traceless, SEC holds): ratio r_ph/r_H >= 3/2 for all charges
import numpy as np
qs=np.linspace(0,0.999999,2001); ratios=(3+np.sqrt(9-8*qs**2))/2/(1+np.sqrt(1-qs**2))
print("RN: min r_ph/r_H over Q/M in [0,1) =", ratios.min())
