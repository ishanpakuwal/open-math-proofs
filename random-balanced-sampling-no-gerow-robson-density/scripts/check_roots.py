import sympy as sp
u,s=sp.symbols('u s')
for n in range(5,61):
    m=n-2; num=0
    for k in range(m+1):
        a=m+1-2*k
        if a>=1: num+=sp.binomial(m,k)*(-1)**k*((a+u)**(m-1)+(a-u)**(m-1))
        elif a==0: num+=sp.binomial(m,k)*(-1)**k*u**(m-1)
    p=sp.Poly(sp.expand(num/sp.integrate(num,(u,0,1))),u)
    terms=[(k[0],c) for k,c in zip(p.monoms(),p.coeffs())]
    ks=sorted(set(k for k,c in terms))
    prod=sp.prod([s+k for k in ks])
    B=sp.Poly(sp.expand(prod+(n-1)*sum(c*sp.cancel(prod/(s+k)) for k,c in terms)),s)
    r=B.nroots(n=30,maxsteps=200)
    nreal=sum(1 for x in r if abs(sp.im(x))<1e-20)
    top=max(r,key=lambda x:sp.re(x))
    print(n,len(r),nreal,sp.N(top,8),flush=True)
