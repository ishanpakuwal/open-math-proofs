# independent check of the 11-element lattice
import itertools
E=[(),(0,),(4,),(1,4),(2,4),(3,4),(1,2,4),(1,3,4),(2,3,4),(1,2,3,4),(0,1,2,3,4)]
E=[frozenset(s) for s in E]; n=len(E)
# closed under intersection?
assert all((a&b) in E for a in E for b in E)
le=lambda i,j:E[i]<=E[j]
meet=lambda i,j:E.index(E[i]&E[j])
def join(i,j):
    ub=[k for k in range(n) if le(i,k) and le(j,k)]
    return [k for k in ub if all(le(k,l) for l in ub)][0]
R=range(n)
msd=all(not(meet(a,b)==meet(a,c) and meet(a,join(b,c))!=meet(a,b)) for a in R for b in R for c in R)
jsd=all(not(join(a,b)==join(a,c) and join(a,meet(b,c))!=join(a,b)) for a in R for b in R for c in R)
dist=all(meet(a,join(b,c))==join(meet(a,b),meet(a,c)) for a in R for b in R for c in R)
cov=lambda i,j:i!=j and le(i,j) and not any(k not in(i,j) and le(i,k) and le(k,j) for k in R)
up=lambda x:[y for y in R if cov(x,y)]
dn=lambda x:[y for y in R if cov(y,x)]
JI=[x for x in R if len(dn(x))==1]; MI=[x for x in R if len(up(x))==1]
def longest(a,b):
    if a==b: return 0
    return max(1+longest(c,b) for c in up(a) if le(c,b))
print('msd',msd,'jsd',jsd,'distributive',dist,'|JI|',len(JI),'|MI|',len(MI),'length',longest(0,n-1))
# left modular elements and a left-modular maximal chain (trim = extremal + left modular)
def lm(x): return all(meet(join(y,x),z)==join(y,meet(x,z)) for y in R for z in R if le(y,z) and y!=z)
LM=[x for x in R if lm(x)]
def chains(a):
    if a==n-1: yield [a]; return
    for c in up(a):
        for ch in chains(c): yield [a]+ch
lmc=[ch for ch in chains(0) if all(x in LM for x in ch)]
print('left-modular chain:',[[sorted(E[x]) for x in ch] for ch in lmc][:1])
# crosscut-simplicial check
def cs():
    for x in R:
        for y in R:
            if not le(x,y) or x==y: continue
            at=[a for a in up(x) if le(a,y)]
            for r in range(1,len(at)):
                for S in itertools.combinations(at,r):
                    j=S[0]
                    for s in S[1:]: j=join(j,s)
                    if j==y: return False
    return True
print('crosscut-simplicial',cs())
# Mobius values
mu={}
def m(x,y):
    if (x,y) in mu: return mu[(x,y)]
    v=1 if x==y else -sum(m(x,z) for z in R if le(x,z) and le(z,y) and z!=y)
    mu[(x,y)]=v; return v
print('mobius values',sorted({m(x,y) for x in R for y in R if le(x,y)}))
