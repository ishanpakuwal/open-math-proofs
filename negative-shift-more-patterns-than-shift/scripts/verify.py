"""Checks for the write-up (run: python3 verify.py)."""
from math import comb
from functools import lru_cache
from itertools import permutations
from sympy import symbols, expand, Poly, divisors, mobius
x=symbols('x')
@lru_cache(None)
def A(m,k):   # Eulerian: perms of [m] with k-1 descents
    if k<1 or k>m: return 0
    if m==1: return 1
    return k*A(m-1,k)+(m+1-k)*A(m-1,k-1)
def Eul(m): return sum(A(m,k)*x**k for k in range(1,m+1))
def Q(n,c):
    return expand(sum(mobius(d)*Eul(n-2*c-1+c//d)*(1-x)**(c-c//d) for d in divisors(c)))
def co(p,N): P=Poly(p,x); return [int(P.coeff_monomial(x**k)) for k in range(N)]
# 1. Q_c[k] = c * #{w in S_N : w restricted to {1..c} is a c-cycle, des(w)=k-1}, N=n-c-1
def iscyc(u):
    c=len(u); s=sorted(u); r={v:i for i,v in enumerate(s)}; f=[r[v] for v in u]
    y=0; L=0
    while True:
        y=f[y]; L+=1
        if y==0: return L==c
for n,c in [(8,3),(9,3),(10,3),(11,5),(12,5)]:
    N=n-c-1; cnt=[0]*(n)
    for w in permutations(range(1,N+1)):
        if iscyc([v for v in w if v<=c]):
            cnt[1+sum(w[i]>w[i+1] for i in range(N-1))]+=1
    assert co(Q(n,c),n)==[c*v for v in cnt], (n,c)
print("1. combinatorial meaning of Q_c checked")
# 2. the Eulerian inequality (Proposition) for 15 <= n <= 80
for n in range(15,81):
    for k in range(2,n-1):
        M=A(n-2,k)-A(n-3,k)
        R=sum(c*comb(c-1,i)*A(n-c-1,k-i) for c in range(3,(n-1)//2+1,2) for i in range(1,c-1,2) if 2<=k-i<=n-c-2)
        assert R<=M,(n,k)
print("2. bound checked n=15..80")
# 3. exact coefficients of D_n for 4 <= n <= 40 from the identity (Step 1)
for n in range(4,41):
    D=expand(2*(Eul(n-2)-Eul(n-3))-2*sum((1-(1-x)**(c-1))*Q(n,c) for c in range(3,(n-1)//2+1,2)))
    d=co(D,n+2)
    assert min(d)>=0 and d[n-2]==2 and all(v==0 for v in d[n-1:]), n
    assert all(v>0 for v in d[2:n-1]), n
print("3. D_n >= 0 coefficientwise for n=4..40 (positive for 2<=k<=n-2)")
