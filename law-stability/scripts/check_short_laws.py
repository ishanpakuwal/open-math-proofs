"""Brute-force check of the Equation 387 example (no dependencies)."""
from itertools import product
def op(x,y): return y if x==0 else (0 if x==y else x)
for n in (2,3,5,10,50):
    bad=[(x,y) for x in range(n) for y in range(n) if op(x,y)!=op(op(y,y),x)]
    assert all(x==0 or x==y for x,y in bad); nc=sum(op(x,y)!=op(y,x) for x in range(n) for y in range(n))
    print("n",n,"violations",len(bad),"of",n*n,"; non-commuting ordered pairs",nc)
    assert len(bad)==2*(n-1) and nc==(n-1)*(n-2)
# every exact model on 1, 2, 3 points is commutative
for n in (1,2,3):
    c=0
    for t in product(range(n),repeat=n*n):
        f=lambda x,y:t[n*x+y]
        if all(f(x,y)==f(f(y,y),x) for x in range(n) for y in range(n)):
            c+=1; assert all(f(x,y)==f(y,x) for x in range(n) for y in range(n))
    print("size",n,"exact models",c,"all commutative")
# Equation 12, x = x◇(y◇z): near model x◇0 = x, otherwise 0; exact models are left projections
def op12(x,y): return x if y==0 else 0
for n in (3,10,40):
    bad=sum(x!=op12(x,op12(y,z)) for x in range(n) for y in range(n) for z in range(n))
    far=sum(op12(x,y)!=x for x in range(n) for y in range(n))
    print("Equation 12: n",n,"violations",bad,"of",n**3,"; entries differing from the only exact table",far,"of",n*n)
    assert bad==(n-1)**2 and far==(n-1)**2
for n in (2,3):
    M=[t for t in product(range(n),repeat=n*n) if all(x==t[n*x+t[n*y+z]] for x in range(n) for y in range(n) for z in range(n))]
    assert M==[tuple(x for x in range(n) for _ in range(n))]; print("size",n,"only exact model is x◇y=x")
