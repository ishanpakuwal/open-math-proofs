import itertools
from fractions import Fraction
from math import comb, gcd
def comps(b,s):
    for c in itertools.combinations(range(b+s-1),s-1):
        prev=-1; out=[]
        for x in c: out.append(x-prev-1); prev=x
        out.append(b+s-1-prev-1); yield out
def run(s,a,b):
    tot=Fraction(0);cnt=0;seen=set();d=b-a
    for U in itertools.combinations(range(s),a):
        u=[1 if i in U else 0 for i in range(s)]
        for v in comps(b,s):
            x={0:0};j=0
            for _ in range(s):
                nj=(j+d)%s; val=x[j]+d+s*(u[(j-a)%s]-v[(j-a)%s])
                if nj in x: assert x[nj]==val
                else: x[nj]=val
                j=nj
            X=[x[i] for i in range(s)]; k=(s*(s-1)//2-sum(X)); assert k%s==0; X=[t+k//s for t in X]
            Y=[X[(i+a)%s]-a+s*u[i] for i in range(s)]
            sz=lambda Z: Fraction(sum(z*z for z in Z)-sum(i*i for i in range(s)),2*s)
            tot+=sz(X)+sz(Y);cnt+=1; seen.add((tuple(sorted(X)),tuple(sorted(Y))))
    return tot/cnt,cnt,len(seen)
bad=0
for s in range(2,7):
  for a in range(s):
    for b in range(0,7):
      if gcd(s,abs(a-b))!=1: continue
      avg,cnt,ns=run(s,a,b); pred=Fraction((s+1)*a*(s-a)+(s-1)*(b-1)*(b+s+1),12)
      ok=avg==pred; bad+= not ok
      if not ok or (s,a,b)==(3,1,2): print(s,a,b,avg,pred,ns,comb(s,a)*comb(s+b-1,b)//s)
print('bad',bad)
