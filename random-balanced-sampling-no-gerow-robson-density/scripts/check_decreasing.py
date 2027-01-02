from fractions import Fraction as Fr
import sympy as sp
u,s=sp.symbols('u s')
def phi(m,y):
    # density of sum of m uniform[-1,1] at y (sympy piecewise via formula)
    return sum(sp.binomial(m,k)*(-1)**k*sp.Max(y+m-2*k,0)**(m-1) for k in range(m+1))/(sp.factorial(m-1)*2**m)
for n in range(5,41):
    m=n-2
    num=sp.expand(sum(sp.binomial(m,k)*(-1)**k*((m+1-2*k+u)**(m-1) if m+1-2*k>0 else 0) for k in range(m+1))+sum(sp.binomial(m,k)*(-1)**k*((m+1-2*k-u)**(m-1) if m+1-2*k-1>=0 else 0) for k in range(m+1)))
    # valid for u in [0,1]: (m+1-2k+u)_+ : positive iff m+1-2k > -u, i.e. m+1-2k>=0 ... handle carefully
    num=0
    for k in range(m+1):
        a=m+1-2*k
        if a>=1: num+=sp.binomial(m,k)*(-1)**k*(a+u)**(m-1)
        elif a==0: num+=sp.binomial(m,k)*(-1)**k*u**(m-1)
        if a>=1: num+=sp.binomial(m,k)*(-1)**k*(a-u)**(m-1)
    p=sp.expand(num/sp.integrate(num,(u,0,1)))
    dec=all(sp.diff(p,u).subs(u,sp.Rational(i,50))<=0 for i in range(1,51))
    c1=p.coeff(u,2)
    # D(s) on (-2,0)
    p0=p.subs(u,0)
    coeffs=[p.coeff(u,j) for j in range(0,m)]
    def D(sv): return 1+(n-1)*(p0/sv+sum(coeffs[j]/(sv+j) for j in range(1,len(coeffs)) if coeffs[j]!=0))
    mx=max(D(sp.Rational(-199+i,100)) for i in range(0,199) if i!=199)
    print(n,dec,float(c1),float(p0),float(mx))
