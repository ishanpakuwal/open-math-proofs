# Burstein math/0206078: Conj 2 bound and word-version strictness, exact integer arithmetic
import itertools, random
from math import comb, log, isqrt
from fractions import Fraction as Fr
def A(m): return [[comb(i+j,i)*comb(2*m-i-j,m-i) for j in range(m+1)] for i in range(m+1)]
def LR(m,t):
    a=A(m); return sum(a[i][j]*a[t[i]][t[j]] for i in range(m+1) for j in range(m+1))-comb(2*m+1,m)**2
# brute force min/max, compare with average bound (trB)^2/(N-1)
for m in range(1,9):
    N=m+1; vals=[LR(m,p) for p in itertools.permutations(range(N))]
    trB=Fr(4**m)-comb(2*m+1,m)
    avg=Fr(sum(vals),len(vals)); assert avg==trB**2/(N-1) if N>1 else True
    assert max(vals)==LR(m,tuple(range(N))) and min(vals)>0
    print(m,min(vals),max(vals),float(Fr(min(vals),max(vals))), float(avg/max(vals)))
# bound ratio avg/max for large m
for m in [10,20,50,100,200,400]:
    N=m+1; a=A(m); r=comb(2*m+1,m)
    mx=sum(x*x for row in a for x in row)-r*r
    trB=4**m-r
    print(m, float(Fr(trB*trB, (N-1)*mx)), "1/(ln m/8-1.8/sqrt m)=", 1/(log(m)/8-1.8/m**.5) if log(m)/8>1.8/m**.5 else None)
# word version: surjections tau:[0,m]->[0,l]
def W(m,l,t):
    a=A(m); b=A(l)
    lhs=sum(a[i][j]*b[t[i]][t[j]] for i in range(m+1) for j in range(m+1))
    rhs=Fr(1)
    from math import factorial as f
    return lhs-Fr(f(2*m+1)*f(2*l+1), f(m)**2*f(l+1)**2)
for m in range(0,7):
    for l in range(0,m+1):
        mn=None
        for t in itertools.product(range(l+1),repeat=m+1):
            if len(set(t))<l+1: continue
            v=W(m,l,t); mn=v if mn is None or v<mn else mn
        assert (mn==0) == (l==0) and mn>=0, (m,l,mn)
print("word version: min difference >=0, =0 only for l=0 (m<=6 all surjections)")
