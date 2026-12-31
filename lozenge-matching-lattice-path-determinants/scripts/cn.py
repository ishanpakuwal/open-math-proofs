import itertools, random, sympy as sp
from math import comb
def setup(d):
    U=[(a,b,d-1-a-b) for a in range(d) for b in range(d-a)]
    D=[(a,b,d-2-a-b) for a in range(d-1) for b in range(d-1-a)]
    return U,D
def mats(d,Tu,Td,k):
    # Tu: set of up triangles in T, Td: set of down triangles in T
    Ul=sorted(Tu); Dl=sorted(Td)
    if len(Ul)!=len(Dl): return None
    Z=sp.zeros(len(Ul),len(Dl))
    for i,u in enumerate(Ul):
        for j,v in enumerate(Dl):
            if sum(abs(x-y) for x,y in zip(u,v))==1: Z[i,j]=1
    U,_=setup(d)
    A=[];E=[]
    for u in U:
        n=list(u); 
        if n[k]==0: nd=None
        else: n[k]-=1; nd=tuple(n)
        inU=u in Tu; inD=(nd in Td) if nd else False
        pt=(d-1-u[1],u[0])
        if inU and not inD: A.append(pt)
        if inD and not inU: E.append(pt)
    if len(A)!=len(E): return ('AE',len(A),len(E))
    N=sp.zeros(len(A),len(E))
    for i,(p,q) in enumerate(A):
        for j,(x,y) in enumerate(E):
            if x>=p and q>=y: N[i,j]=comb(x-p+q-y,x-p)
    return abs(Z.det()), abs(N.det()), Z.per() if len(Ul)<=10 else None
def tri_region(d,gens):
    U,D=setup(d)
    inI=lambda m: any(all(m[i]>=g[i] for i in range(3)) for g in gens)
    return {u for u in U if not inI(u)},{v for v in D if not inI(v)}
# calibrate: triangular regions
random.seed(1)
for k in range(3):
    ok=0;bad=0
    for trial in range(60):
        d=random.randint(3,7)
        gens=[(random.randint(0,d),random.randint(0,d),random.randint(0,d)) for _ in range(random.randint(1,3))]
        Tu,Td=tri_region(d,gens)
        r=mats(d,Tu,Td,k)
        if r is None or r[0]=='AE': continue
        if r[0]==r[1]: ok+=1
        else: bad+=1
    print('k',k,'ok',ok,'bad',bad)
print('---')
random.seed(2)
cases=[]
while len(cases)<40:
    d=random.randint(3,8)
    gens=[(random.randint(0,d-1),random.randint(0,d-1),random.randint(0,d-1)) for _ in range(random.randint(1,4))]
    Tu,Td=tri_region(d,gens)
    if len(Tu)==len(Td) and len(Tu)>0: cases.append((d,Tu,Td))
for k in range(3):
    res=[]
    for d,Tu,Td in cases:
        r=mats(d,Tu,Td,k); res.append(r if r[0]=='AE' else (r[0]==r[1], r[0]))
    print(k, sum(1 for r in res if r[0] is True), sum(1 for r in res if r[0] is False), sum(1 for r in res if r[0]=='AE'), [r[1] for r in res if r[0] is not 'AE'][:15])
