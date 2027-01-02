import itertools
from fractions import Fraction as F
from sympy import Poly, symbols, factor_list, GF
from sympy.abc import t
q=2
def polys(n):
    for c in itertools.product(range(q),repeat=n):
        yield Poly([1]+list(c),t,modulus=q)
def divcount(P,r):
    # number of monic divisors of degree r
    _,fl=P.factor_list()
    # exponents by irreducible degrees
    items=[(f.degree(),e) for f,e in fl]
    # count ways sum of deg*k = r, 0<=k<=e
    ways={0:1}
    for d,e in items:
        nw={}
        for s,w in ways.items():
            for k in range(e+1): nw[s+d*k]=nw.get(s+d*k,0)+w
        ways=nw
    return ways.get(r,0), items
for n in (3,4):
  for r in range(1,n):
    tot=F(0)
    for P in polys(n):
        if P.eval(0)%q==0: continue
        dr,items=divcount(P,r)
        w=F(1,q**n)
        for d,e in items: w/= (1-F(1,q**d))
        tot+=dr*w
    print(n,r,tot)
