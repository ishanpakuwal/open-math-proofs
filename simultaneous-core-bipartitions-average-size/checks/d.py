exec(open('c.py').read().split('if __name__')[0])
from fractions import Fraction
from math import gcd
import sys
N=int(sys.argv[1]); mode=sys.argv[2]
P=[p for n in range(N+1) for p in partitions(n)]
cores={}
def C(s): 
    if s not in cores: cores[s]=[p for p in P if iscore(p,s)]
    return cores[s]
def go(cond,s,pred,name):
    out=[];  
    for NN in (N//2,N):
        r=[(l,m) for l in C(s) for m in C(s) if sum(l)+sum(m)<=NN and cond(l,m)]
        out.append((len(r),Fraction(sum(sum(l)+sum(m) for l,m in r),len(r)),max(sum(l)+sum(m) for l,m in r)))
    ok = out[0][0]==out[1][0]
    print(name,out[1],"pred",pred,"STABLE" if ok else "unstable", "MATCH" if ok and out[1][1]==pred else ("??" if not ok else "MISMATCH"),flush=True)
if mode=='47':
  for s in range(2,6):
    for a in range(0,s):
      for b in range(0,7):
        if gcd(s,abs(a-b))!=1: continue
        go(lambda l,m: core_s(l,m,s,0,a) and core_s(l,m,0,0,b), s, Fraction((s+1)*a*(s-a)+(s-1)*(b-1)*(b+s+1),12), f"4.7 s={s} a={a} b={b}")
if mode=='48':
  for s in range(2,6):
    for t in range(s,9):
      if gcd(s,t)!=1: continue
      for a in range(0,s):
        go(lambda l,m: core_s(l,m,s,0,a) and core_s(l,m,t,0,a), s, Fraction((s-1)*(t-1)*(s+t-2*a+1)-2*a*a+2*a,12), f"4.8 s={s} t={t} a={a}")
if mode=='46':
  for s in range(2,7):
    for a in range(0,s):
      for b in range(0,s):
        if gcd(s,abs(a-b))!=1: continue
        go(lambda l,m: core_s(l,m,s,0,a) and core_s(l,m,s,0,b), s, Fraction((s+1)*(a*(s-a)+b*(s-b)+1-s),12), f"4.6 s={s} a={a} b={b}")
