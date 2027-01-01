import sys
from math import gcd
from itertools import combinations_with_replacement
def divs(n): return [d for d in range(1,n+1) if n%d==0]
def lcm(a,b): return a*b//gcd(a,b)
def ordm(k,b):
    if b==1: return 1
    e=1; x=k%b
    while x!=1: x=x*k%b; e+=1
    return e
def split(k,l):
    a=1
    for p in range(2,l+1):
        if l%p==0 and all(p%q for q in range(2,p)) and k%p==0:
            while l%(a*p)==0: a*=p
    return a,l//a
def formula(k,l):
    a,b=split(k,l)
    if k%a: return None
    if a==1: return sorted(b*d for d in divs(ordm(k,b)))
    types=[(bi,bi*d) for bi in divs(b) for d in divs(ordm(k,bi))]
    R=set()
    for r in range(1,a+1):
        for combo in combinations_with_replacement(types,r):
            L=1
            for bi,_ in combo: L=lcm(L,bi)
            if L!=b: continue
            if r==1 and combo[0][0]==1: continue
            R.add(1+sum(sz for _,sz in combo))
    return sorted(R)
if __name__=="__main__":
    k,l=int(sys.argv[1]),int(sys.argv[2]); print(formula(k,l))
