import sys
from fractions import Fraction
from math import gcd, comb
sys.path.insert(0,'.')
exec(open('c.py').read().split('def run')[0])
def stcores(s,t):
    # (s,t)-cores have size <= (s^2-1)(t^2-1)/24
    M=(s*s-1)*(t*t-1)//24
    out=[]
    for n in range(M+1):
        for p in partitions(n):
            if iscore(p,s) and iscore(p,t): out.append(p)
    return out
for s in range(2,6):
  for t in range(s+1,9):
    if gcd(s,t)!=1: continue
    if (s*s-1)*(t*t-1)//24>40: continue
    C=stcores(s,t)
    for a in range(s):
      r=[(l,m) for l in C for m in C if core_s(l,m,s,0,a) and core_s(l,m,t,0,a)]
      avg=Fraction(sum(sum(l)+sum(m) for l,m in r),len(r))
      pred=Fraction((s-1)*(t-1)*(s+t-2*a+1)-2*a*a+2*a,12)
      print(s,t,a,len(r),avg,pred,avg==pred,flush=True)
