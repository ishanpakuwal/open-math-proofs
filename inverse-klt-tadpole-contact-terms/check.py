from fractions import Fraction as F
from math import comb
LM,NM=22,48
k={}
def cat(m): return comb(2*m,m)//(m+1)
for L in range(LM+1):
  for n in range(NM+1-L, 0, -1) if False else range(1,NM+2):
    pass
# order: L increasing; within L, n=1 needs kappa_{L,1} via kappa_{l,1}kappa_{L-l,1}, l=1..L-1, plus kappa_{L-1,2}
K=[[0]*(NM+LM+3) for _ in range(LM+1)]
for n in range(1,NM+LM+2):
  s=sum(K[0][kk]*K[0][n-kk+1] for kk in range(2,n))  # k=1,n terms zero (kappa01=0)
  K[0][n]=s+(1 if n==3 else 0)
for L in range(1,LM+1):
  top=NM+LM+1-L
  for n in range(1,top+1):
    s=0
    for l in range(0,L+1):
      for kk in range(1,n+1):
        if (l,kk)==(0,1) or (l,kk)==(L,n): continue
        if (L-l,n-kk+1)==(L,n) or (l,kk)==(L,n): continue
        s+=K[l][kk]*K[L-l][n-kk+1]
    K[L][n]=s+K[L-1][n+1]
print([K[2*l][1] for l in range(1,12)])
print([F(3**l,2*(4*l-1))*cat(2*l) for l in range(1,12)])
print(all(K[2*l][1]==F(3**l,2*(4*l-1))*cat(2*l) for l in range(1,12)))
import sympy as sp
x=sp.symbols('n')
from math import factorial
for L in range(1,13):
  pts=[(n,F(K[L][n]*factorial(L),4**((L-1)//2)*cat((n-1)//2))) for n in range(1,NM+1) if (L+n)%2==1]
  P=sp.interpolate([(a,sp.Rational(b.numerator,b.denominator)) for a,b in pts[:L+1]],x)
  ok=all(P.subs(x,a)==sp.Rational(b.numerator,b.denominator) for a,b in pts)
  print(L,ok,sp.factor(P), sp.Poly(P,x).all_coeffs())
