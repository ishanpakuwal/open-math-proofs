import numpy as np, itertools, sys
from fractions import Fraction
res={}
for n in range(3,41):
    js=np.arange(n)
    gens=list(range(1,n//2+1))
    for r in range(1,min(4,len(gens))+1):
        for S in itertools.combinations(gens,r):
            lam=np.zeros(n)
            for s in S:
                mult=1 if 2*s==n else 2
                lam+=mult*(1-np.cos(2*np.pi*js*s/n))
            if np.any(lam[1:]<1e-9): continue
            R=2/n*np.sum(1/lam[1:])
            f=Fraction(R).limit_denominator(10**6)
            if abs(float(f)-R)<1e-10 and f.denominator<=60:
                res.setdefault(f,[]).append((n,S))
ints=[f for f in res if f.denominator==1]
print('integers:',sorted(ints)[:10])
print('small denominators found:',len(res))
for f in sorted(res)[:0]: pass
dens={}
for f in res: dens.setdefault(f.denominator,[]).append(f)
for d in sorted(dens)[:20]: print(d, sorted(dens[d])[:8])
