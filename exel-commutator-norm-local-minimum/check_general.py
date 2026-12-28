import numpy as np
from scipy.linalg import expm
def run(n,k,z,w,mode):
    lam=np.exp(2j*np.pi*k/n); th=2*np.pi*k/n; c=2*np.cos(th); N=n+1
    O=np.diag(lam**np.arange(n)); S=np.roll(np.eye(n),1,axis=0).astype(complex)
    u0=np.zeros((N,N),complex); u0[:n,:n]=O; u0[n,n]=z
    v0=np.zeros((N,N),complex); v0[:n,:n]=S; v0[n,n]=w
    ev,V=np.linalg.eig(S)
    # choose eigenvector of S with mu=sigma*conj(w), nu=angle(mu) in (0,th)
    best=None
    for i in range(n):
        g=np.cos(th-np.angle(ev[i]*np.conj(w)))+np.cos(np.angle(ev[i]*np.conj(w)))-np.cos(th)-1
        if best is None or g>best[0]: best=(g,V[:,i]/np.linalg.norm(V[:,i]))
    g,psi=best
    P=np.zeros((N,N),complex); P[:n,n]=psi; P[n,:n]=psi.conj()
    def herm(p):
        M=np.zeros((N,N),complex); idx=0
        for i in range(n):
            M[i,i]=p[idx]; idx+=1
        for i in range(n):
            for j in range(i+1,n):
                M[i,j]=p[idx]+1j*p[idx+1]; M[j,i]=np.conj(M[i,j]); idx+=2
        return M
    np_=n*n
    def fam(t,p): return u0@expm(1j*(t*P+t*t*herm(p[:np_]))), v0@expm(1j*(t*t*herm(p[np_:])))
    def schur(t,p):
        u,v=fam(t,p); G=u@v@u.conj().T@v.conj().T; X=G+G.conj().T-c*np.eye(N)
        return (X[:n,:n]-np.outer(X[:n,n],X[n,:n])/X[n,n])/t**2
    t=1e-4; Y0=schur(t,np.zeros(2*np_))
    cols=[schur(t,np.eye(2*np_)[q])-Y0 for q in range(2*np_)]
    vec=lambda M: np.concatenate([M.real.ravel(),M.imag.ravel()])
    A=np.array([vec(q) for q in cols]).T; cc=np.trace(Y0).real/n
    p=np.linalg.lstsq(A,vec(cc*np.eye(n)-Y0),rcond=None)[0]
    thr=abs(lam-1); out=[]
    for tt in [1e-2,1e-3]:
        u,v=fam(tt,p); out.append((np.linalg.norm(u@v-v@u,2)-thr)/tt**2)
    return 2*g, np.trace(Y0).real, out
for args in [(3,1,1,np.exp(0.5j)),(4,1,np.exp(0.4j),np.exp(0.3j)),(5,2,1,1),(7,3,np.exp(1j),np.exp(2j)),(5,1,1,np.exp(-0.2j))]:
    r=run(*args,None); print(args[:2],round(r[0],4),round(r[1],4),[round(x,4) for x in r[2]])
