import itertools, sys
from fractions import Fraction
from math import comb, gcd
def sizes(s,a,b):
    tot=Fraction(0); cnt=0; seen=set()
    d=b-a
    for U in itertools.combinations(range(s),a):
        u=[1 if i in U else 0 for i in range(s)]
        for V in itertools.combinations(range(s),b):
            v=[1 if i in V else 0 for i in range(s)]
            x={0:0}; j=0
            for _ in range(s-1):
                nj=(j+d)%s; x[nj]=x[j]+d+s*(u[(j-a)%s]-v[(j-a)%s]); j=nj
            # check closure
            nj=(j+d)%s; assert x[nj]==x[j]+d+s*(u[(j-a)%s]-v[(j-a)%s]), 'closure'
            X=[x[i] for i in range(s)]
            k=(s*(s-1)//2 - sum(X)); assert k%s==0; k//=s
            X=[t+k for t in X]
            Y=[X[(i+a)%s]-a+s*u[i] for i in range(s)]
            def sz(Z):
                assert len({z%s for z in Z})==s and sum(Z)==s*(s-1)//2
                return Fraction(sum(z*z for z in Z)-sum(i*i for i in range(s)),2*s)
            S=sz(X)+sz(Y); tot+=S; cnt+=1
            seen.add((tuple(sorted(X)),tuple(sorted(Y))))
    return tot/cnt, cnt, len(seen)
for s in range(2,9):
    for a in range(s):
        for b in range(s):
            if a==b or gcd(s,abs(a-b))!=1: continue
            avg,cnt,ns=sizes(s,a,b)
            pred=Fraction((s+1)*(a*(s-a)+b*(s-b)+1-s),12)
            print(s,a,b,avg,pred,'OK' if avg==pred else 'XX', cnt, ns, comb(s,a)*comb(s,b)//s)
