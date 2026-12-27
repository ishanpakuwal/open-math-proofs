# F_r(x): exponential generating function  z / ((1+xz)^(1/x) - 1) = sum F_r(x) z^r / r!
# (Alabdulmohsin arXiv 2106.07621, eq. (2.2); = Carlitz's degenerate Bernoulli numbers beta_r(x)).
# Exact rational coefficients; exact real-root counts by Sturm sequences (sympy count_roots).
from fractions import Fraction as Fr
import math, sympy as sp
R=40
def add(a,b):
    n=max(len(a),len(b)); return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(n)]
def mul(a,b):
    r=[Fr(0)]*(len(a)+len(b)-1)
    for i,ai in enumerate(a):
        if ai:
            for j,bj in enumerate(b): r[i+j]+=ai*bj
    return r
sc=lambda a,c:[c*t for t in a]
# log(1+xz)/x = sum_k (-1)^(k-1) x^(k-1) z^k / k
Lc=[[Fr(0)]]+[[Fr(0)]*(k-1)+[Fr((-1)**(k-1),k)] for k in range(1,R+3)]
e=[[Fr(1)]]
for n in range(1,R+3):
    s=[Fr(0)]
    for k in range(1,n+1): s=add(s,sc(mul(Lc[k],e[n-k]),Fr(k)))
    e.append(sc(s,Fr(1,n)))
q=e[1:]
inv=[[Fr(1)]]
for m in range(1,R+1):
    s=[Fr(0)]
    for j in range(1,m+1): s=add(s,mul(q[j],inv[m-j]))
    inv.append(sc(s,Fr(-1)))
x=sp.symbols('x')
print("check small cases (paper Table 2.1 / Bernoulli at x=0):")
for r in range(1,6):
    F=sum(sp.Rational(t.numerator,t.denominator)*math.factorial(r)*x**i for i,t in enumerate(inv[r]))
    print("  F_%d ="%r, sp.factor(F), "  F(0) =",F.subs(x,0), " B_r =",sp.bernoulli(r) if r!=1 else "-1/2 (B_1 convention)")
print("r  degree  #real roots  #roots in [-1,1]  #non-real")
for r in range(2,R+1):
    F=sum(sp.Rational(t.numerator,t.denominator)*math.factorial(r)*x**i for i,t in enumerate(inv[r]))
    P=sp.Poly(F,x); d=P.degree(); nr=P.count_roots(); ni=P.count_roots(-1,1)
    print(r,d,nr,ni,d-nr, "  <-- conjecture fails" if d-nr>0 else "")
    if r==18: print("   F_18 =",F)
