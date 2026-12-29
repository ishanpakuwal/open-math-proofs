"""Check of the law (x◇y)◇(z◇w) = (x◇(z◇w))◇y and its near models (no dependencies)."""
from itertools import product
import random
random.seed(3)
def model(q):
    N=4*q; rho=lambda x: x+q if x<q else (x-q if x<2*q else x)
    E=[(k,x) for k in 'pts' for x in range(N)]+[('o',0)]
    R=lambda b,x: (x+b[1])%N if b[0]=='t' else rho(x) if b[0]=='s' else (x+1)%N
    return N,rho,E,(lambda a,b:('p',R(b,a[1])) if a[0]=='p' else ('o',0))
law=lambda f,x,y,z,w: f(f(x,y),f(z,w))==f(f(x,f(z,w)),y)
for q in (1,2,3):
    N,rho,E,f=model(q)
    Z=sorted({f(z,w) for z in E for w in E})          # all products
    bad=[(x,y) for x in E for y in E if any(f(f(x,y),c)!=f(f(x,c),y) for c in Z)]
    print("q",q,"size",len(E),"bad (x,y):",len(bad),"of",len(E)**2)
    assert all(x[0]=='p' and y[0]=='s' and x[1]%q==q-1 for x,y in bad) and len(bad)<=4*N
for q in (1,2,5,40):
    N,rho,E,f=model(q)
    assert all(rho(rho(x))==x for x in range(N)) and all(rho((x+2*q)%N)!=(rho(x)+2*q)%N for x in range(N))
    print("q",q,"swap fails to commute with +1 at",sum(rho((x+1)%N)!=(rho(x)+1)%N for x in range(N)),"points, with +2q at all",N)
