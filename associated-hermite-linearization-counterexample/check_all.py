import sympy as sp, itertools
x,c=sp.symbols('x c')
H=[sp.Integer(1),x]
for n in range(1,14): H.append(sp.expand(x*H[n]-(c+n-1)*H[n-1]))
# moments via Dyck paths: mu_n = sum weighted; compute by continued fraction recursion
from functools import lru_cache
@lru_cache(None)
def mom(n,h):  # paths of length n from height h to 0, steps NE weight1, SE from height j weight (j-1+c)
    if n==0: return sp.Integer(1) if h==0 else sp.Integer(0)
    r=mom(n-1,h+1)
    if h>0: r+= (h-1+c)*mom(n-1,h-1)
    return sp.expand(r)
def L(p):
    p=sp.Poly(sp.expand(p),x); return sp.expand(sum(coef*mom(m[0],0) for m,coef in zip(p.monoms(),p.coeffs())))
def matchings(vs):
    if not vs: yield []; return
    a=vs[0]
    for i in range(1,len(vs)):
        b=vs[i]
        for m in matchings(vs[1:i]+vs[i+1:]): yield [(a,b)]+m
def gf(sizes):
    blocks=[]; pos=0
    for s in sizes: blocks.append(list(range(pos,pos+s))); pos+=s
    blk={v:i for i,b in enumerate(blocks) for v in b}
    tot=0
    for M in matchings(list(range(pos))):
        if any(blk[a]==blk[b] for a,b in M): continue
        w=1
        for (a,b) in M:
            # right crossing: edge (p,q) with a<p<b<q
            rc=any(a<p<b<q for (p,q) in M)
            w*= 1 if rc else c
        tot+=w
    return sp.expand(tot)
bad=[]
for total in range(2,13,2):
    for k in range(2,6):
        for sizes in itertools.combinations_with_replacement(range(1,total),k):
            if sum(sizes)!=total: continue
            lhs=L(sp.prod([H[s] for s in sizes]))
            rhs=gf(list(sizes))
            if sp.expand(lhs-rhs)!=0: bad.append((sizes,lhs,rhs))
            if sp.expand(lhs-rhs)!=0: print("FAIL",sizes)
print('bad',len(bad)); [print(b) for b in bad[:5]]
print('checks')
print(sp.factor(L(H[3]*H[3]*H[4])), sp.factor(gf([3,3,4])), sp.factor(gf([3,4,3])), sp.factor(gf([4,3,3])))
print(sp.factor(L(H[2]**3)), gf([2,2,2]))
print([sp.factor(L(H[n]*H[m])) for n in range(4) for m in range(4)])
# independent moments via nonnested weighting
def mu_nonnested(n):
    tot=0
    for M in matchings(list(range(n))):
        w=1
        for (a,b) in M:
            w*= 1 if any(p<a and b<q for (p,q) in M) else c
        tot+=w
    return sp.expand(tot)
print([sp.expand(mu_nonnested(n)-mom(n,0)) for n in range(0,11,2)])
