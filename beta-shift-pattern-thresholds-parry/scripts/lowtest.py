import sys, itertools
from B import B
from mpmath import mp, mpf, floor
mp.dps=60
sys.setrecursionlimit(10000)
def bhat(u,p):
    f=lambda b: sum(int(c)*b**-(i+1) for i,c in enumerate(u)) + b**-len(u)*sum(int(c)*b**-(i+1) for i,c in enumerate(p))/(1-b**-len(p)) -1
    lo,hi=mpf(1)+mpf(10)**-30,mpf(2)
    for _ in range(190):
        m=(lo+hi)/2
        if f(m)>0: lo=m
        else: hi=m
    return lo
def pattern(b,x,n):
    pts=[]
    for i in range(n):
        pts.append(x); x=b*x-floor(b*x)
    srt=sorted(range(n),key=lambda i:pts[i]); pi=[0]*n
    for r,i in enumerate(srt): pi[i]=r+1
    return tuple(pi)
L=int(sys.argv[1])
seen=set()
for tot in range(1,L+1):
  for lu in range(0,tot):
    lp=tot-lu
    for u in itertools.product('01',repeat=lu):
      for p in itertools.product('01',repeat=lp):
        u_=''.join(u);p_=''.join(p)
        if '1' not in p_: continue
        s=(u_+p_*40)[:60]
        if s[0]=='0': continue
        if any(s[k:k+50]>s[:50] for k in range(1,20)): continue
        # quasi-greedy requires all shifts <= s (and minimal period rep)
        b=bhat(u_,p_)
        key=round(float(b),8)
        if key in seen: continue
        seen.add(key)
        # minimal N for this beta: use the shortest (u,p) found first since tot increasing
        N=tot; n=N+1
        res=[]
        for d in [mpf(10)**-8]:
          for e in [mpf(10)**-20]:
            for sgn in [+1,-1]:
              pi=pattern(b*(1+sgn*d),1-e,n)
              res.append((sgn,''.join(map(str,pi)),round(B(pi),6)))
        ok=any(abs(r[2]-float(b))<1e-5 for r in res)
        print(key,u_,p_,N,ok,res)
