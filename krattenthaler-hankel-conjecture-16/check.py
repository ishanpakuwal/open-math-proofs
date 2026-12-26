# Checks for Krattenthaler arXiv:2103.03969, Conjecture 16 (both Hankel determinants).
# (1) Direct exact determinants (Fractions) at Y=0 and Y=1 for n<=24, compared with the closed forms.
# (2) The Christoffel-transform quantities used in the proof, for k<=60, and the periodicity of the kernel terms.
from fractions import Fraction as F
from math import comb, cos, pi
def c(m): k=(m+1)//2; return comb(2*k,k)
def det(M):
    M=[r[:] for r in M]; n=len(M); d=F(1)
    for i in range(n):
        piv=next(r for r in range(i,n) if M[r][i]!=0)
        if piv!=i: M[i],M[piv]=M[piv],M[i]; d=-d
        d*=M[i][i]
        for r in range(i+1,n):
            f=M[r][i]/M[i][i]
            for cc in range(i,n): M[r][cc]-=f*M[i][cc]
    return d
def T(k,x):
    a,b=F(1),F(x)
    if k==0: return a
    for _ in range(k-1): a,b=b,2*x*b-a
    return b
def closed0(n,Y):  # 2(-1)^n T_n(-1/2) 2^{-(n-1)^2} (floor((2n+1)/3) Y + 1)
    return 2*(-1)**n*T(n,F(-1,2))/F(2**((n-1)**2))*((2*n+1)//3*Y+1)
def kappa1(n): return F((4*n+2)//3,2) if n%2==0 else F((4*n+4)//3,2)
def closed1(n,Y):  # 2^{1-n(n-1)} W_n (kappa_n Y + 1)
    W=T(n,F(-1,2))*T(n+1,F(0))-T(n+1,F(-1,2))*T(n,F(0))
    return F(2)/F(2**(n*(n-1)))*W*(kappa1(n)*Y+1)
ok=True
for n in range(1,25):
    for Y in (F(0),F(1),F(-3,7)):
        for shift,cl in ((0,closed0),(1,closed1)):
            M=[[Y+F(c(i+j+shift),2**(i+j+shift)) for j in range(n)] for i in range(n)]
            if det(M)!=cl(n,Y): ok=False; print("MISMATCH",shift,n,Y)
print("direct determinants agree with closed forms, n<=24, three values of Y:",ok)
# W_n = (-1)^{floor(n/6)} * (1/2 or 1): table
print("W_n for n=1..12:",[T(n,F(-1,2))*T(n+1,F(0))-T(n+1,F(-1,2))*T(n,F(0)) for n in range(1,13)])
# (2) kernel terms
def p(k,x): return F(1) if k==0 else T(k,x)/2**(k-1)
def h(k): return F(1) if k==0 else F(1,2**(2*k-1))
z1=F(-1,2); z2=F(0)
def q(k,x): r=p(k+1,z1)/p(k,z1); return (p(k+1,x)-r*p(k,x))/(x-z1)
def h1(k): return -(p(k+1,z1)/p(k,z1))*h(k)
def hs(k): return 2*(-(q(k+1,z2)/q(k,z2)))*h1(k)
def s(k,x): rho=q(k+1,z2)/q(k,z2); return (q(k+1,x)-rho*q(k,x))/(x-z2)
t0=[q(k,F(1))**2/(2*h1(k)) for k in range(61)]
t1=[s(k,F(1))**2/hs(k) for k in range(61)]
print("shift 0 kernel terms k=0..11:",[str(x) for x in t0[:12]])
print("shift 1 kernel terms k=0..11:",[str(x) for x in t1[:12]])
print("periodic mod 3 (shift 0) for k<=60:",all(t0[k]==t0[k%3] for k in range(61)))
print("periodic mod 6 (shift 1) for k<=60:",all(t1[k]==t1[k%6] for k in range(61)))
print("partial sums match floor formulas n<=61:",all(sum(t0[:n])==(2*n+1)//3 and sum(t1[:n])==kappa1(n) for n in range(1,62)))
# (3) The formulas as printed on page 19 of arXiv:2103.03969v1, compared with the true determinants.
def printed17(n,Y): return -F(1,2**((n-1)**2))*(Y*(n-3)+1)
def printed18(n,Y):
    m=(4*n+2)//3 if n%2==0 else (4*n+4)//3
    return (-1)**(n//6)*F(1,2**(n*(n-1)))*(F(m,2)*Y+1)
for name,pr,cl in (("(7.17)",printed17,closed0),("(7.18)",printed18,closed1)):
    good=[n for n in range(1,25) if all(pr(n,Y)==cl(n,Y) for Y in (F(0),F(1)))]
    print(name,"as printed holds for n in",good,"(n<=24); first failure n =",min(set(range(1,25))-set(good)))
