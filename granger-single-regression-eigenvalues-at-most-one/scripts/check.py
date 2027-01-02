import numpy as np, scipy.linalg as sl
rng=np.random.default_rng(3)
worst=0
for t in range(3000):
    nx,ny,p=rng.integers(1,4),rng.integers(1,4),rng.integers(1,4); n=nx+ny
    A=[rng.standard_normal((n,n))*rng.uniform(0.1,0.8)/np.sqrt(n) for _ in range(p)]
    for Ak in A: Ak[:nx,nx:]=0   # null: y does not cause x
    # companion
    C=np.zeros((n*p,n*p)); C[:n,:]=np.hstack(A); C[n:,:-n]=np.eye(n*(p-1)) if p>1 else C[n:,:-n]
    if max(abs(np.linalg.eigvals(C)))>=0.98: continue
    L=rng.standard_normal((n,n)); S=L@L.T+0.05*np.eye(n)
    SS=np.zeros((n*p,n*p)); SS[:n,:n]=S
    G=sl.solve_discrete_lyapunov(C,SS)
    Gi=np.linalg.inv(G)
    yi=[k*n+j for k in range(p) for j in range(nx,n)]
    IG=Gi[np.ix_(yi,yi)]
    Ayy=[Ak[nx:,nx:] for Ak in A]
    Cy=np.zeros((ny*p,ny*p)); Cy[:ny,:]=np.hstack(Ayy); 
    if p>1: Cy[ny:,:-ny]=np.eye(ny*(p-1))
    Syx=S[nx:,nx:]-S[nx:,:nx]@np.linalg.solve(S[:nx,:nx],S[:nx,nx:])
    SSy=np.zeros((ny*p,ny*p)); SSy[:ny,:ny]=Syx
    Gy=sl.solve_discrete_lyapunov(Cy,SSy)
    lam=np.linalg.eigvals(IG@Gy).real.max()
    worst=max(worst,lam)
print('max eigenvalue',worst)
