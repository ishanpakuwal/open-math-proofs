import sys
from fractions import Fraction
from functools import lru_cache
sys.setrecursionlimit(10000)
def partitions(n, maxp=None):
    if maxp is None: maxp=n
    if n==0: yield (); return
    for p in range(min(n,maxp),0,-1):
        for r in partitions(n-p,p): yield (p,)+r
L=80  # window for beta sets
def beta(lam,shift=0):
    # finite representation: elements >= -L
    s=set(); 
    for a in range(1,L+len(lam)+5):
        x=(lam[a-1] if a<=len(lam) else 0)-a+shift
        if x>=-L: s.add(x)
    return frozenset(s)
def sup(A,B): # A ⊇ B within window [-L+? ...] compare only elements > -L+10
    return all(x in A for x in B if x>-L+10)
def core_s(lam,mu,s,c,d):
    if s==0:
        Bl=beta(lam,c); Bm=beta(mu,d)
        return sup(Bm,Bl) if c<=d else sup(Bl,Bm)
    e=(c-d)%s
    return sup(beta(lam,e),beta(mu)) and sup(beta(mu),beta(lam,e-s))
def iscore(lam,s):
    B=beta(lam); return sup(B,frozenset(x-s for x in B))
def run(N,cond):
    P=[p for n in range(N+1) for p in partitions(n)]
    res=[(l,m) for l in P for m in P if len(l)+len(m)<=N*2 and sum(l)+sum(m)<=N and cond(l,m)]
    return res
def report(name,N,cond,pred):
    for NN in (N-6,N):
        r=run(NN,cond)
        avg=Fraction(sum(sum(l)+sum(m) for l,m in r),len(r)) if r else None
        mx=max(sum(l)+sum(m) for l,m in r)
    print(name,"count",len(r),"avg",avg,"pred",pred,"maxsize",mx,"(stable if maxsize<<N)",flush=True)
if __name__=="__main__":
    import itertools
    N=int(sys.argv[1])
    from math import gcd
    for s in range(2,6):
      for a in range(0,s):
        for b in range(0,6):
          if gcd(s,abs(a-b))!=1: continue
          cond=lambda l,m: core_s(l,m,s,0,a) and core_s(l,m,0,0,b)
          pred=Fraction((s+1)*a*(s-a)+(s-1)*(b-1)*(b+s+1),12)
          report(f"C47 s={s} a={a} b={b}",N,cond,pred)
