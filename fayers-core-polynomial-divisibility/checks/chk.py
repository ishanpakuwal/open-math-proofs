from math import comb, factorial
import sympy as sp
S=sp.symbols('s')
def lah(t,m): return factorial(t)//factorial(m)*comb(t-1,m-1)
def rising(x,k):
    r=1
    for i in range(k): r*=(x+i)
    return r
def f(t): return sp.expand(sum(lah(t,m)*rising(S+1,m-1) for m in range(1,t+1)))
for t in range(1,16):
    ft=f(t)
    # recurrence and closed form checks
    cf=sp.expand(sp.cancel(factorial(t)*sum(sp.expand_func(sp.binomial(S,k))*comb(t-1,k-1)*2**(t-k) for k in range(1,t+1))/S))
    assert sp.expand(ft-cf)==0
    if t>=2:
        r=-t-(-1)**t
        print(t, ft.subs(S,r), sp.factor(ft))
# brute-force core counts
def parts(n,mx=None):
    if mx is None: mx=n
    if n==0: yield (); return
    for k in range(min(n,mx),0,-1):
        for p in parts(n-k,k): yield (k,)+p
def hooks(p):
    conj=[sum(1 for x in p if x>j) for j in range(p[0])] if p else []
    return [p[i]-j+conj[j]-i-1 for i in range(len(p)) for j in range(p[i])]
from math import gcd
for t in range(1,6):
  for s in range(1,9):
    if gcd(s,t)!=1: continue
    N=(s*s)//4+2  # max size is at most that of an (s,s+t)-core; use (s,s+t)-core bound
    N=(s*s-1)*((s+t)**2-1)//24 if s>1 else 0
    if N>40: continue
    c=sum(1 for n in range(N+1) for p in parts(n) if all((h-s)<0 or (h-s)%t for h in hooks(p)))
    pred=sp.Rational(2**s,2**t)*f(t).subs(S,s)/factorial(t)
    print('count',s,t,c,pred,c==pred)
