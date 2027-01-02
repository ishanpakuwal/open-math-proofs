# Model: p(x,y) ∝ (1+x+x^2+y^2+2x^2y^2)^-2 ; X->Y: Y = sigma(X) N, f=0, N density (2/pi)(1+n^2)^-2
import mpmath as mp
mp.mp.dps=30
c=lambda x:1+x+x*x; B=lambda x:1+2*x*x
sig=lambda x:mp.sqrt(c(x)/B(x))
L=lambda x:((1+2*x)/c(x)-4*x/B(x))/2          # sigma'/sigma
px_un=lambda x:sig(x)*c(x)**-2
A=lambda x:mp.diff(lambda t:mp.log(px_un(t)),x)-L(x)
Cp=lambda x:L(x)/sig(x)
Ct=lambda x:-L(x)
# noise moments of w=u*pn'/pn=-4u^2/(1+u^2) under (2/pi)(1+u^2)^-2: E[(u^2/(1+u^2))^k]
def Ek(k): return mp.quad(lambda u:(u*u/(1+u*u))**k*(2/mp.pi)*(1+u*u)**-2,[-mp.inf,0,mp.inf])
m=[1]+[(-4)**k*Ek(k) for k in (1,2,3)]
print('m=',[mp.nstr(v,15) for v in m])
Z=mp.quad(px_un,[-mp.inf,0,mp.inf])
I=lambda f:mp.quad(lambda x:f(x)*px_un(x),[-mp.inf,-1,0,1,mp.inf])/Z
a0=I(lambda x:A(x)**3); a1=3*m[1]*I(lambda x:A(x)**2*Cp(x)); a2=3*m[2]*I(lambda x:A(x)*Cp(x)**2); a3=m[3]*I(lambda x:Cp(x)**3)
print('a0..a3=',[mp.nstr(v,15) for v in (a0,a1,a2,a3)])
print('a3 check vs exact:',mp.nstr(m[3]*4*mp.pi*(56*mp.sqrt(2)-45*mp.sqrt(3))/27/Z,15))
print('P(1) printed =',mp.nstr(a0+a1+a2+a3,15))
T=I(lambda x:A(x)**3+3*A(x)**2*Ct(x)*m[1]+3*A(x)*Ct(x)**2*m[2]+Ct(x)**3*m[3]); print('true (corrected C) =',mp.nstr(T,10))
