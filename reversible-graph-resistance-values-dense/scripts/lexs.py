import numpy as np, itertools
from fractions import Fraction
def circ_spec(n,S):
    js=np.arange(n); lam=np.zeros(n)
    for s in S:
        lam+= (1 if 2*s==n else 2)*(1-np.cos(2*np.pi*js*s/n))
    return lam
specs=[]
for n in range(2,25):
    gens=list(range(1,n//2+1))
    for r in range(1,min(3,len(gens))+1):
        for S in itertools.combinations(gens,r):
            lam=circ_spec(n,S)
            deg=round(lam.max()) # not degree; compute degree directly
            d=sum(1 if 2*s==n else 2 for s in S)
            specs.append((n,S,lam,d))
print(len(specs))
found={}
# G[H]: R = R(G)/c^2 + (2/c) sum_{eta != 0} 1/(eta + d_G c); H need not be connected -> allow eta = 0 extra mult? use H with its full spectrum minus one zero
for (n,S,lam,d) in specs:
    if np.any(lam[1:]<1e-9): continue
    RG=2/n*np.sum(1/lam[1:])
    for (c,T,eta,dh) in specs:
        if c>16: continue
        # H connected or not: eta[1:] terms (one zero removed); disconnected H has extra zeros: fine, formula 1/(0+dc)
        R=RG/c**2+(2/c)*np.sum(1/(eta[1:]+d*c))
        f=Fraction(R).limit_denominator(10**5)
        if abs(float(f)-R)<1e-11 and f.denominator<=12 and f<6:
            found.setdefault(f,(n,S,c,T))
    # empty H of size c
    for c in range(1,30):
        R=RG/c**2+2*(c-1)/(c*c*d)
        f=Fraction(R).limit_denominator(10**5)
        if abs(float(f)-R)<1e-11 and f.denominator<=12 and f<6: found.setdefault(f,(n,S,c,'empty'))
for f in sorted(found): print(f, found[f])
