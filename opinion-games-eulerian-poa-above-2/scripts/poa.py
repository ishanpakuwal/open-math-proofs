import numpy as np, itertools, networkx as nx
from scipy.linalg import eigh
def poa(W):
    n=len(W); D=np.diag(W.sum(1)); assert np.allclose(W.sum(0),W.sum(1))
    L=D-W; Ls=D-(W+W.T)/2; I=np.eye(n)
    A=np.linalg.inv(I+L)
    # NE cost matrix: (A-I)^T(A-I) + 2 A^T Ls A
    Cne=(A-I).T@(A-I)+2*A.T@Ls@A
    Copt=2*Ls@np.linalg.inv(I+2*Ls); Copt=(Copt+Copt.T)/2
    Cne=(Cne+Cne.T)/2
    # Copt is PD (Ls PSD... kernel = constants: Copt has kernel 1). restrict to 1-perp? NE cost at s=1: z=1 cost 0. so fine
    U=np.linalg.svd(np.ones((n,1)))[0][:,1:]
    vals=eigh(U.T@Cne@U,U.T@Copt@U,eigvals_only=True)
    return vals.max()
rng=np.random.default_rng(0)
best=0
# directed cycles with chords forming Eulerian: union of directed cycles
for t in range(3000):
    n=rng.integers(3,9); W=np.zeros((n,n))
    cyc=rng.permutation(n); w0=rng.exponential()
    for a,b in zip(cyc,np.roll(cyc,-1)): W[a,b]+=w0
    for c in range(rng.integers(0,4)):
        k=rng.integers(2,n+1); cyc=rng.permutation(n)[:k]; w=rng.exponential() if rng.random()<0.5 else 1.0
        for a,b in zip(cyc,np.roll(cyc,-1)): W[a,b]+=w
    p=poa(W)
    if p>best: best=p; print(t,n,round(p,5),flush=True); bestW=W
np.save('bestW.npy',bestW)
