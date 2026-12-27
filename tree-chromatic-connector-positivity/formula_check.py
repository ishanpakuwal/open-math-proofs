import sympy as sp, sys
from sympy.utilities.iterables import partitions
from math import factorial
n=int(sys.argv[1]); h=sp.symbols('h1:%d'%(n+1))
def hmono(mu): 
    r=1
    for p in mu: r*=h[p-1]
    return r
def p_in_h(r):
    s=0
    for P in partitions(r):
        mu=[k for k,m in P.items() for _ in range(m)]; l=len(mu)
        den=1
        for m in P.values(): den*=factorial(m)
        s+=(-1)**(l-1)*sp.Rational(r*factorial(l-1),den)*hmono(mu)
    return s
pr={r:p_in_h(r) for r in range(1,n+1)}
def z(P):
    r=1
    for k,m in P.items(): r*=k**m*factorial(m)
    return r
res={}
for P in partitions(n):
    lam=[k for k,m in P.items() for _ in range(m)]; l=len(lam)
    pl=1
    for k in lam: pl*=pr[k]
    pl=sp.expand(pl)/z(P)
    for a in range(1,n):
        for b in range(0,n-a):
            psi=(-1)**(a+b)*sp.binomial(l-1,l-n+a+b)*sum(sp.binomial(k-1,a) for k in lam)
            res[(a,b)]=res.get((a,b),0)+psi*pl
# signed: coefficient of h_mu times (-1)^(n-l(mu))
v=sp.symbols('v')
A=sum(h[i-1]*v**i for i in range(1,n+1))
Lc=sp.Poly(sp.expand(sum(sp.Rational(1,m)*A**m for m in range(1,n+1))),v)
Lc={k[0]:c for k,c in Lc.terms() if k[0]<=n}; Lam=sum(c*v**k for k,c in Lc.items())
ok=True
for (a,b),val in res.items():
    d=n-1-a-b
    Gam=sum(sp.binomial(r-1,a)*Lc.get(r,0)*v**r for r in range(1,n+1))
    F=sp.Poly(sp.expand(Gam*(1-A)*Lam**d/sp.factorial(d)),v).coeff_monomial(v**n)
    P1=sp.Poly(sp.expand(val),*h); 
    signed=sum(c*(-1)**(n-sum(m))*sp.prod([h[i]**e for i,e in enumerate(m)]) for m,c in P1.terms())
    if sp.expand(signed-F)!=0: ok=False; print("mismatch",a,b)
print("n",n,"match",ok)
