import numpy as np, itertools, sys
rng=np.random.default_rng(int(sys.argv[3]) if len(sys.argv)>3 else 0)
n=int(sys.argv[1]); k=int(sys.argv[2])
def L(V):  # V: (m+1) x d vertices of an m-simplex; return normal Gram (m+1)x(m+1)
    E=(V[1:]-V[0]).T; G=E.T@E; M=np.linalg.inv(G); m=M.shape[0]
    Lm=np.zeros((m+1,m+1)); Lm[1:,1:]=M; s=M.sum(1); Lm[0,1:]=-s; Lm[1:,0]=-s; Lm[0,0]=s.sum(); return Lm
faces=list(itertools.combinations(range(n+1),k+1))
def viol(V):
    worst=0
    for F in faces:
        Lm=L(V[list(F)]); D=np.sqrt(np.diag(Lm)); C=Lm/np.outer(D,D); np.fill_diagonal(C,-1); worst=max(worst,C.max())
    return worst
def score(V):
    Lm=L(V); D=np.sqrt(np.diag(Lm)); C=Lm/np.outer(D,D); np.fill_diagonal(C,-9)
    row=np.sort(C,axis=1)[:,::-1]
    return row[:,n-k].max()   # (n-k+1)-th largest cosine of some row; >0 means violation
best=None
for trial in range(60):
    V=np.vstack([np.zeros(n),np.eye(n)])+0.3*rng.standard_normal((n+1,n))
    # first project to feasibility
    f=lambda V: score(V)-50*max(0,viol(V))
    cur=f(V); step=0.2
    for it in range(1500):
        W=V+step*rng.standard_normal(V.shape)
        try: val=f(W)
        except np.linalg.LinAlgError: continue
        if val>cur: V,cur=W,val
        if it%250==249: step*=0.6
    if best is None or cur>best[0]: best=(cur,V.copy(),viol(V),score(V)); print(trial,cur,best[2],best[3],flush=True)
    if best[3]>1e-3 and best[2]<=0: print("FOUND",repr(best[1])); break
