# Fast computation of signed xi(mu,a,b) = coeff of h_mu in [v^n] Gamma(1-A) Lambda^d / d!, via partitions
import sys
from fractions import Fraction
from math import comb, factorial
from collections import defaultdict
n=int(sys.argv[1])
# polynomials: dict degree -> dict(partition tuple sorted desc -> Fraction)
def mul(P,Q,N):
    R=defaultdict(lambda: defaultdict(Fraction))
    for d1,a in P.items():
        for d2,b in Q.items():
            if d1+d2>N: continue
            for m1,c1 in a.items():
                for m2,c2 in b.items():
                    R[d1+d2][tuple(sorted(m1+m2,reverse=True))]+=c1*c2
    return R
A={i:{(i,):Fraction(1)} for i in range(1,n+1)}
one={0:{():Fraction(1)}}
# Lambda = sum A^m/m
Lam=defaultdict(lambda: defaultdict(Fraction)); P=one
for m in range(1,n+1):
    P=mul(P,A,n)
    for d,a in P.items():
        for mu,c in a.items(): Lam[d][mu]+=c/m
oneMinusA={0:{():Fraction(1)}}
for i in range(1,n+1): oneMinusA[i]={(i,):Fraction(-1)}
LamPow=[one]
for d in range(1,n): LamPow.append(mul(LamPow[-1],Lam,n))
def z(mu):
    r=1
    from collections import Counter
    for k,m in Counter(mu).items(): r*=k**m*factorial(m)
    return r
neg=0; nonint=0; nonint_m=0; tot=0
for a in range(1,n):
    Gam={r:{mu:c*comb(r-1,a) for mu,c in Lam[r].items()} for r in Lam}
    G1=mul(Gam,oneMinusA,n)
    for b in range(0,n-a):
        d=n-1-a-b
        X=mul(G1,LamPow[d],n).get(n,{})
        for mu,c in X.items():
            c=c/factorial(d); tot+=1
            if c<0: neg+=1
            if (c*z(mu)).denominator!=1: nonint+=1
            from collections import Counter
            mf=1
            for k,m in Counter(mu).items(): mf*=factorial(m)
            if (c*mf).denominator!=1: nonint_m+=1
print("n",n,"terms",tot,"negative",neg,"z-nonintegral",nonint,"mfact-nonintegral",nonint_m)
