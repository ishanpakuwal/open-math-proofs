# Checks three standard facts used in the proof:
# (1) |lambda| = (sum x^2 - sum_{i<s} i^2)/(2s) for an s-core with s-set X (all s-cores of size <= 24, s <= 6);
# (2) hypergeometric prefix covariance; (3) the kernel sums  sum_t m(t,t) and sum_{t,T} m(t,T).
import itertools, sympy as sp
from fractions import Fraction
def partitions(n, maxp=None):
    if maxp is None: maxp=n
    if n==0: yield (); return
    for p in range(min(n,maxp),0,-1):
        for r in partitions(n-p,p): yield (p,)+r
def beta(lam,s): return set((lam[i] if i<len(lam) else 0)-(i+1) for i in range(len(lam)+3*s+5)), -(len(lam)+3*s+5)
def iscore(lam,s):
    B,lo=beta(lam,s); return all((b-s in B) or b-s<lo for b in B)
def sset(lam,s):
    B,lo=beta(lam,s); return [min(n for n in range(lo,max(B)+s+1) if n%s==i and n not in B) for i in range(s)]
bad=0
for S in range(2,7):
    for n in range(25):
        for lam in partitions(n):
            if not iscore(lam,S): continue
            X=sset(lam,S); sh=S*(S-1)//2-sum(X); assert sh%S==0; X=[x+sh//S for x in X]
            if Fraction(sum(x*x for x in X)-sum(i*i for i in range(S)),2*S)!=n: bad+=1
print('(1) size formula mismatches:',bad)
for S,A in [(6,2),(7,3),(5,4)]:
    L=list(itertools.combinations(range(S),A)); n=len(L)
    for t in range(S+1):
        for T in range(t,S+1):
            E=lambda f: Fraction(sum(f(c) for c in L),n); W=lambda c,k: sum(1 for x in c if x<k)
            assert E(lambda c:W(c,t)*W(c,T))-E(lambda c:W(c,t))*E(lambda c:W(c,T))==Fraction(A*(S-A)*t*(S-T),S*S*(S-1))
print('(2) hypergeometric covariance ok')
s,t,T=sp.symbols('s t T',integer=True,positive=True); m=lambda t,T: t*(s-T)/s**2
d1=sp.summation(m(t,t),(t,0,s-1)); d2=d1+2*sp.summation(sp.summation(m(t,T),(T,t+1,s-1)),(t,0,s-1))
print('(3) sum m(t,t) =',sp.factor(d1),'; sum m(t,T) =',sp.factor(d2))
