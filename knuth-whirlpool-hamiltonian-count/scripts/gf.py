import sys
from tm import letters,compatible
from fractions import Fraction
import sympy as sp
m=int(sys.argv[1])
L=letters(m)
first=[x for x in L if 'L' not in x[1]]; last=set(x for x in L if 'R' not in x[1])
T={A:[B for B in L if compatible(A,B,m)] for A in L}
# reachable from first
reach=set(first); fr=list(first)
while fr:
    A=fr.pop()
    for B in T[A]:
        if B not in reach: reach.add(B); fr.append(B)
# co-reachable to last
rev={}
for A in L:
    for B in T[A]: rev.setdefault(B,[]).append(A)
co=set(last); fr=list(last)
while fr:
    B=fr.pop()
    for A in rev.get(B,[]):
        if A not in co: co.add(A); fr.append(A)
S=reach&co
print('letters',len(L),'useful states',len(S),flush=True)
N=2*len(S)+10
v={A:1 for A in first if A in S}; res=[sum(c for A,c in v.items() if A in last)]
for n in range(2,N+1):
    w={}
    for A,c in v.items():
        for B in T[A]:
            if B in S: w[B]=w.get(B,0)+c
    v=w; res.append(sum(c for A,c in v.items() if A in last))
print('terms',res[:20])
# Berlekamp-Massey over Q
def bm(s):
    s=[Fraction(x) for x in s]
    C=[Fraction(1)];B=[Fraction(1)];L_=0;mm=1;b=Fraction(1)
    for n in range(len(s)):
        d=s[n]+sum(C[i]*s[n-i] for i in range(1,L_+1))
        if d==0: mm+=1; continue
        Tt=C[:]; coef=d/b
        C=C+[Fraction(0)]*(len(B)+mm-len(C))
        for i in range(len(B)): C[i+mm]-=coef*B[i]
        if 2*L_<=n: L_=n+1-L_; B=Tt; b=d; mm=1
        else: mm+=1
    return C[:L_+1]
C=bm(res)
z=sp.symbols('z')
den=sum(sp.Rational(c.numerator,c.denominator)*z**i for i,c in enumerate(C))
ser=sum(r*z**(i+1) for i,r in enumerate(res))
num=sp.expand(sp.series(ser*den,z,0,len(C)+2).removeO())
num=sum(num.coeff(z,k)*z**k for k in range(0,len(C)+1))
print('recurrence order',len(C)-1)
print('denominator',sp.factor(den))
print('numerator',sp.factor(num))
chk=sp.series(num/den,z,0,N+1).removeO()
print('check all terms', all(chk.coeff(z,i+1)==r for i,r in enumerate(res)))
