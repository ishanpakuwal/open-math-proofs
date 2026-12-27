"""Independent check of the classification through Eq. (3.31): p, q are the numerator and\ndenominator of gamma; p^2+31q^2 must divide the resultant 2^35 5^6 7^2 31^4, so the search is complete.\nPrints (m2, p, q). No part of the Lean proof."""
from math import isqrt,gcd
from fractions import Fraction as F
from sympy.ntheory.residue_ntheory import sqrt_mod_iter
def m2(p,q):
    N=-(-5363*q*q-62*p*q+53*p*p)*(18480991*q**4+359538*p*q**3-116516*p*p*q*q-1058*p**3*q+21*p**4)
    D=4*(31*q*q+p*p)*(-31*q*q-9*p*q+6*p*p)*(-527*q*q+82*p*q+97*p*p)
    return F(N,D) if D else None
sol=set()
for a in range(36):
 for b in range(7):
  for c in range(3):
   for e in range(2):
    d=2**a*5**b*7**c*31**e
    cand=set()
    if d<200000:
        for q in range(isqrt(d//31)+1):
            r=d-31*q*q; p=isqrt(r)
            if p*p==r and gcd(p,q)==1: cand|={(p,q),(-p,q)}
    else:
        for r0 in sqrt_mod_iter(-31%d,d):
            x,y=d,int(r0)
            while y*y>=d: x,y=y,x%y
            t=d-y*y
            if t%31==0:
                q=isqrt(t//31)
                if q*q*31==t and gcd(y,q)==1: cand|={(y,q),(-y,q)}
    for p,q in cand:
        v=m2(p,q)
        if v is not None and v.denominator==1: sol.add((int(v),p,q))
for s in sorted(sol): print(s)
