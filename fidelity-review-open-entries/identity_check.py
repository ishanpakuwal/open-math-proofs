import numpy as np
rng=np.random.default_rng(5)
def rs(d,k):
    G=rng.normal(size=(d,k))+1j*rng.normal(size=(d,k)); R=G@G.conj().T; return R/np.trace(R).real
def FN(r,s): return np.trace(r@s).real+np.sqrt(max(0,1-np.trace(r@r).real))*np.sqrt(max(0,1-np.trace(s@s).real))
def u(r):
    d=r.shape[0]; m=1-1/d
    return np.concatenate([(r-np.eye(d)/d).flatten(),[np.sqrt(max(0,1-np.trace(r@r).real))]])/np.sqrt(m)
err=0
for t in range(5000):
    d=rng.integers(2,7); r,s=rs(d,rng.integers(1,d+1)),rs(d,rng.integers(1,d+1))
    a=(d-2)/(2*(d-1)); FC=a+(1-a)*FN(r,s)
    c=np.vdot(u(r),u(s)).real
    err=max(err,abs(FC-(1+c)/2),abs(np.linalg.norm(u(r))-1))
print("max error",err)
