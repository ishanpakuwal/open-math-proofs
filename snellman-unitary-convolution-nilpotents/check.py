# Coordinator's tree construction in the square-free ring (functions on finite sets of variables,
# disjoint-union convolution). Node v = heap index (root 1, children 2v, 2v+1); variables ('c',v), ('d',v).
from itertools import combinations
def mul(f,g):
    h={}
    for a,x in f.items():
        for b,y in g.items():
            if not a&b:
                h[a|b]=h.get(a|b,0)+x*y
    return {k:v for k,v in h.items() if v}
def add(*fs):
    h={}
    for f in fs:
        for k,v in f.items(): h[k]=h.get(k,0)+v
    return {k:v for k,v in h.items() if v}
def neg(f): return {k:-v for k,v in f.items()}
def var(t,v): return {frozenset([(t,v)]):1}
def depth(v): return v.bit_length()-1
def F(v,n):
    if depth(v)>=n: return {}
    a=F(2*v,n); b=F(2*v+1,n); c=var('c',v); d=var('d',v)
    return add(mul(a,b), mul(c,d), mul(a,c), neg(mul(b,d)))
for n in range(1,5):
    f=F(1,n); sq=mul(f,f)
    print('depth',n,'terms',len(f),'coeffs',sorted(set(f.values())),'square terms',len(sq))
# compatibility: F^(n+1) with depth-n variables killed equals F^(n)
for n in range(1,4):
    big=F(1,n+1); small=F(1,n)
    kill={k:v for k,v in big.items() if all(depth(x[1])<n for x in k)}
    print('compat',n,kill==small)
# depth-k monomials
for k in range(0,4):
    f=F(1,k+1); m=frozenset([(t,v) for v in range(2**k,2**(k+1)) for t in 'cd'])
    print('depth-k monomial',k,f.get(m))
# Check in the actual ring of arithmetic functions with unitary convolution, depth 3:
import sympy, math
from itertools import combinations
n=3; f=F(1,n)
nodes=[v for v in range(1,2**n)]
pr={}; k=0
P=list(sympy.primerange(2,200))
for v in nodes:
    for t in 'cd': pr[(t,v)]=P[k]; k+=1
val={math.prod(pr[x] for x in S):c for S,c in f.items()}
def unitary_sq(N):
    s=0
    for dv in sympy.divisors(N):
        if math.gcd(dv,N//dv)==1: s+=val.get(dv,0)*val.get(N//dv,0)
    return s
Ns=set(a*b for a in val for b in val if math.gcd(a,b)==1)
bad=[N for N in Ns if unitary_sq(N)!=0]
print('unitary check depth 3: products tested',len(Ns),'nonzero',len(bad))
# also squares / non-coprime products can't contribute; check a sample of all divisor-closed N
