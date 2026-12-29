import numpy as np
from scipy.linalg import sqrtm
rng=np.random.default_rng(1)
def rs(d,rank=None):
    r=rank or d
    G=rng.normal(size=(d,r))+1j*rng.normal(size=(d,r)); R=G@G.conj().T; return R/np.trace(R).real
def FA(r,s): return (np.trace(sqrtm(r)@sqrtm(s)).real)**2
def FN(r,s): return np.trace(r@s).real+np.sqrt(max(0,1-np.trace(r@r).real))*np.sqrt(max(0,1-np.trace(s@s).real))
def FC(r,s):
    d=r.shape[0]; rr=1/(d-1); return (1-rr)/2+(1+rr)/2*FN(r,s)
def FAM(r,s): return 2*np.trace(r@s).real/(np.trace(r@r).real+np.trace(s@s).real)
worst=0
for t in range(2000):
    d=rng.integers(2,5); k=[rng.integers(1,d+1) for _ in range(3)]
    a,b,s=rs(d,k[0]),rs(d,k[1]),rs(d,k[2]); p=rng.random()
    v=FA(p*a+(1-p)*b,s)-(p*FA(a,s)+(1-p)*FA(b,s))
    worst=min(worst,v)
print("FA separate concavity worst",worst)
def tri(F,f,N=200):
    w=0
    for t in range(N):
        d=rng.integers(2,5); x,y,z=[rs(d,rng.integers(1,d+1)) for _ in range(3)]
        D=lambda u,v: f(min(1,max(0,F(u,v))))
        w=min(w,D(x,z)+D(z,y)-D(x,y))
    return w
print("FAM sqrt(1-F)",tri(FAM,lambda F:np.sqrt(1-F)))
print("FC arccos sqrtF",tri(FC,lambda F:np.arccos(np.sqrt(F))))
print("FC sqrt(1-sqrtF)",tri(FC,lambda F:np.sqrt(1-np.sqrt(F))))
w=0
for t in range(30000):
    d=rng.integers(2,5); a,b,c,e=[rs(d,rng.integers(1,d+1)) for _ in range(4)]; p=rng.random()
    w=min(w,FN(p*a+(1-p)*b,p*c+(1-p)*e)-p*FN(a,c)-(1-p)*FN(b,e))
print("FN joint",w)
w=0
for t in range(30000):
    d=rng.integers(2,6); a,b,c=[rs(d,rng.integers(1,d+1)) for _ in range(3)]
    P=np.diag(np.diag(c)) if False else None
    da,db=np.diag(np.diag(a)),np.diag(np.diag(b))
    w=min(w,FN(da,db)-FN(a,b))
print("FN dephasing",w)
