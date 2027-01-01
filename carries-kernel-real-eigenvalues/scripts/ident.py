import sympy as sp
from ev import kern
x,q,t=sp.symbols('x q t')
def A(N,c,b):
    # numerator of sum_m C(bm+c+N-1,N-1) q^m times (1-q)^N, truncated exactly
    M=N+2
    s=sum(sp.binomial(b*m+c+N-1,N-1)*q**m for m in range(M+N))
    e=sp.expand(s*(1-q)**N); return sp.Poly(sum(e.coeff(q,i)*q**i for i in range(N)),q)
ok=True
for b in (2,3,4,5,7):
    for n in range(1,13):
        c=kern(b,n+3)
        K=sp.Matrix(n,n,lambda i,j: c[j-i+1] if j-i+1>=0 else 0)
        D=sp.expand((x*sp.eye(n)-K).det())
        a=A(n+2,b-1,b).as_expr()
        R=sp.expand(sp.cancel(x**n*a.subs(q,(x-1)/x)))/b**(n+1)
        if sp.expand(D-R)!=0: ok=False; print('FAIL',b,n,sp.factor(D/R))
print('identity ok' if ok else 'fail')
