"""Checks for the proof that the short-chord distribution of linear chord diagrams is log-concave
(Cameron-Killpatrick, DMTCS 21(2) 2019 #11, Conjecture 1). Exact rational arithmetic."""
from fractions import Fraction as F
from math import factorial
from itertools import combinations
import sympy as sp

def rows(nmax):                      # recurrence (4) of the paper
    R=[[1]]
    for m in range(1,nmax+1):
        p=R[-1]; g=lambda s: p[s] if 0<=s<len(p) else 0
        R.append([g(s-1)+(2*m-2-s)*g(s)+(s+1)*g(s+1) for s in range(m+1)])
    return R
def brute(n):                        # direct count of matchings of [2n] by short chords
    from collections import Counter
    cnt=Counter()
    def rec(free,short):
        if not free: cnt[short]+=1; return
        a=free[0]
        for b in free[1:]:
            rest=[x for x in free if x!=a and x!=b]
            rec(rest,short+(b==a+1))
    rec(list(range(1,2*n+1)),0)
    return [cnt[s] for s in range(n+1)]
R=rows(200)
print("recurrence = direct count, n<=6:", all(R[n]==brute(n) for n in range(1,7)))
def c_seq(N,rmax):                   # (r+1)c_{r+1} = (N+r-2)c_r + 2c_{r-1}
    c=[F(1),F(N-2)]
    for r in range(1,rmax): c.append(((N+r-2)*c[r]+2*c[r-1])/(r+1))
    return c
ok=True
for n in range(1,201):
    c=c_seq(n+1,n+1)
    ok&=all(R[n][s]==F(factorial(n),factorial(s))*c[n-s]/2**(n-s) for s in range(n+1))
print("formula L(n,s) = n!/s! * c_{n-s}/2^(n-s), n<=200:", ok)
print("rows log-concave, n<=200:", all(R[n][s]**2>=R[n][s-1]*R[n][s+1] for n in range(2,201) for s in range(1,n)))
print("c_r log-concave for N=4..120, r<=400:", all((lambda c: all(c[r]**2>=c[r-1]*c[r+1] for r in range(1,400)))(c_seq(N,401)) for N in range(4,121)))
r,t=sp.symbols('r t',nonnegative=True); a=r+2+t
E=(r+1)**2*(4*a+16)-(a+1)**2-(2*r+3)*((a-1)**2+8*r)
print("E - 2(a+1)(r+2)(a-1) =", sp.factor(sp.expand(E-2*(a+1)*(r+2)*(a-1))))
N=sp.symbols('N'); print("base case: (3N-7)^2-((N-1)^2+16) =", sp.factor(sp.expand((3*N-7)**2-((N-1)**2+16))))
