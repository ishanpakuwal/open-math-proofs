import sympy as sp
s,a,b,t,T=sp.symbols('s a b t T',integer=True)
d=b-a
CovU=lambda t,T: a*(s-a)*t*(s-T)/(s**2*(s-1))       # hypergeometric prefix sums
CovV=lambda t,T: b*(b+s)*t*(s-T)/(s**2*(s+1))       # uniform weak compositions (Dirichlet-multinomial, alpha=1)
def ES(Emean, Cov):
    S2=sp.summation(Cov(t,t)+Emean(t)**2,(t,0,s-1))
    cs=sp.summation(Cov(t,t),(t,0,s-1))+2*sp.summation(sp.summation(Cov(t,T),(T,t+1,s-1)),(t,0,s-1))
    return sp.simplify(S2-(cs+sp.summation(Emean(t),(t,0,s-1))**2)/s)
Eq=lambda t: t*d+s*(t*a/s-t*b/s)
Cq=lambda t,T: s**2*(CovU(t,T)+CovV(t,T))
Er=lambda t: t*d+s*((t+1)*a/s-t*b/s)
Cr=lambda t,T: s**2*(CovU(t+1,T+1)+CovV(t,T))
tot=sp.simplify((ES(Eq,Cq)+ES(Er,Cr)-s*(s**2-1)/6)/(2*s))
pred=((s+1)*a*(s-a)+(s-1)*(b-1)*(b+s+1))/12
print(sp.factor(tot)); print(sp.simplify(tot-pred))
