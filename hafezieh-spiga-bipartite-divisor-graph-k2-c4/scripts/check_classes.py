import numpy as np, itertools
p=13; z12=2  # 2 has order 12 mod 13
zeta=[pow(z12,i,p) for i in range(12)]
# element arrays
N=p**5*12
idx=np.arange(N)
k=idx%12; r=idx//12
z=r%p; r//=p; y2=r%p; r//=p; y1=r%p; r//=p; x2=r%p; r//=p; x1=r%p
def enc(x1,x2,y1,y2,z,k): return ((((x1*p+x2)*p+y1)*p+y2)*p+z)*12+k
def phi_pow(x1,x2,y1,y2,z,kk):  # apply phi^kk, D=diag(zeta^2,zeta), y by D^{-1}
    a=np.array([pow(z12,(2*j)%12,p) for j in range(12)]); b=np.array([pow(z12,j%12,p) for j in range(12)])
    ai=np.array([pow(z12,(-2*j)%12,p) for j in range(12)]); bi=np.array([pow(z12,(-j)%12,p) for j in range(12)])
    return (a[kk]*x1)%p,(b[kk]*x2)%p,(ai[kk]*y1)%p,(bi[kk]*y2)%p,z
def emul(A,B):
    return ((A[0]+B[0])%p,(A[1]+B[1])%p,(A[2]+B[2])%p,(A[3]+B[3])%p,(A[4]+B[4]+A[0]*B[2]+A[1]*B[3])%p)
def einv(A):
    return ((-A[0])%p,(-A[1])%p,(-A[2])%p,(-A[3])%p,(-A[4]+A[0]*A[2]+A[1]*A[3])%p)
# check phi is automorphism on random samples
rng=np.random.default_rng(1)
for _ in range(5):
    A=tuple(rng.integers(0,p,5)); B=tuple(rng.integers(0,p,5))
    kk=np.array(rng.integers(0,12))
    lhs=phi_pow(*emul(A,B),kk); rhs=emul(phi_pow(*A,kk),phi_pow(*B,kk))
    assert all(int(u)==int(v) for u,v in zip(lhs,rhs))
E=(x1,x2,y1,y2,z)
perms=[]
for f in [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0)]:
    F=tuple(np.full(N,c) for c in f)
    Fi=einv(F)
    img=emul(emul(F,E),phi_pow(*Fi,k))
    perms.append(enc(*img,k))
perms.append(enc(*phi_pow(*E,np.ones(N,dtype=int)),k))
inv=[np.argsort(P) for P in perms]
lab=idx.copy()
while True:
    old=lab.copy()
    for P in perms+inv:
        lab=np.minimum(lab,lab[P])
        lab=lab[lab]  # pointer jump
    if (old==lab).all(): break
roots,sizes=np.unique(lab,return_counts=True)
print("classes",len(roots), "order",N)
# orbit sizes of <phi> on F13^4
from collections import Counter
V=list(itertools.product(range(p),repeat=4))
seen=set();C=Counter()
for v in V:
    if v in seen or v==(0,0,0,0): continue
    o=set();w=v
    while w not in o:
        o.add(w); w=((zeta[2]*w[0])%p,(zeta[1]*w[1])%p,(zeta[10]*w[2])%p,(zeta[11]*w[3])%p)
    seen|=o; C[len(o)]+=1
print("phi-orbit sizes on nonzero vectors",dict(C))
