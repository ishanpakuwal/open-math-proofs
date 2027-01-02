from fractions import Fraction as F
from sympy import mobius, divisors
X=10; Y=10   # truncate x^X (exclusive), y^Y
# series: dict (i,j)->coef for x^i y^j, i may be negative internally? avoid: build log terms directly with valuations
def mul(A,B):
    C={}
    for (i,j),a in A.items():
        for (k,l),b in B.items():
            if i+k<X and j+l<Y: C[(i+k,j+l)]=C.get((i+k,j+l),0)+a*b
    return C
def add(A,B,c=1):
    C=dict(A)
    for k,v in B.items(): C[k]=C.get(k,0)+c*v
    return C
def exp(A):
    R={(0,0):F(1)}; T={(0,0):F(1)}
    for n in range(1,X+Y):
        T=mul(T,A); T={k:v/n for k,v in T.items()}
        if not T: break
        R=add(R,T)
    return R
def Npoly(d): # N_d as dict power of q -> coef
    P={}
    for e in divisors(d): P[e]=P.get(e,0)+F(int(mobius(d//e)),d)
    pass
    return P
def logser_1plus(u_terms, maxn):  # log(1+U) where U given as dict
    R={}; T={(0,0):F(1)}
    for n in range(1,maxn):
        T=mul(T,u_terms)
        R=add(R,T,F((-1)**(n+1),n))
    return R
# log L(0) = log(1-x) + sum_d N_d * log(1/(1-a) - a) ; 1/(1-a)-a = 1 + a^2 + a^3 + ... = 1 + a^2/(1-a)
# log H = sum_d N_d * log(1 + y^d a^2 (1-a)/(1-a+a^2))
# do in variable a=x^d first (single var series), then multiply by N_d q^e = x^{-e}
def one_var_log(coeffs, n):  # log(1+sum c_k t^k), coeffs dict k->c, up to t^n
    # power series log
    res=[F(0)]*(n+1); U=[F(0)]*(n+1)
    for k,c in coeffs.items():
        if k<=n: U[k]+=c
    P=[F(1)]+[F(0)]*n
    for m in range(1,n+1):
        P=[sum(P[i]*U[k-i] for i in range(k+1)) for k in range(n+1)]
        for k in range(n+1): res[k]+=P[k]*F((-1)**(m+1),m)
    return res
logL0={}; logH={}
# log(1-x)
pass
for d in range(1,X+1):
    N=Npoly(d)
    # L0 factor: log(1 + a^2/(1-a)) in a, need a-degree up to (X-1+d)/d
    n=(X-1+d)//d+1
    c={k:F(1) for k in range(2,n+1)}
    la=one_var_log(c,n)
    for k in range(n+1):
        if la[k]==0: continue
        for e,ce in N.items():
            i=d*k-e
            if 0<=i<X: logL0[(i,0)]=logL0.get((i,0),0)+ce*la[k]
    # H factor: log(1 + s*g(a)), g(a)=a^2(1-a)/(1-a+a^2); log = sum_m (-1)^{m+1} s^m g^m/m
    # g as series in a
    g=[F(0)]*(n+2)
    # 1/(1-a+a^2) series
    inv=[F(0)]*(n+2); inv[0]=F(1)
    for k in range(1,n+2): inv[k]=inv[k-1]-(inv[k-2] if k>=2 else 0)
    base=[F(0)]*(n+2); base[2]=F(1); base[3]=F(-1)
    g=[sum(base[i]*inv[k-i] for i in range(k+1)) for k in range(n+2)]
    gm=[F(1)]+[F(0)]*(n+1)
    for m in range(1,Y):
        if d*m>=Y: break
        gm=[sum(gm[i]*g[k-i] for i in range(k+1)) for k in range(n+2)]
        for k in range(n+2):
            if gm[k]==0: continue
            for e,ce in N.items():
                i=d*k-e
                if 0<=i<X: logH[(i,d*m)]=logH.get((i,d*m),0)+ce*gm[k]*F((-1)**(m+1),m)
L0=exp(logL0); H=exp(logH)
# L(y)= L0 * (1-xy) * H / (1-y)
G=mul(L0,H)
def cr(r):
    out=[F(0)]*X
    for (i,j),v in G.items():
        if j<=r: out[i]+=v
    return out
for r in range(0,8):
    c=cr(r); print(r," ".join(f"{str(c[i])}x^{i}" for i in range(X) if c[i]!=0))
def omega(m):
    P={(0,0):F(1)}
    for i in range(1,m+1):
        if i<X: P=mul(P,{(0,0):F(1),(i,0):F(-1)})
    return P
print("M version:")
for r in range(1,8):
    c=cr(r); C={(i,0):c[i] for i in range(X)}
    C=mul(mul(C,omega(r)),omega(X))
    print(r," ".join(f"{str(C.get((i,0),0))}x^{i}" for i in range(X) if C.get((i,0),0)!=0))
