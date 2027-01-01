import numpy as np, itertools, sys
from setup import *
kk=int(sys.argv[1])
G=np.load('G.npy'); R0=rigid(X0)
combs=np.array(list(itertools.combinations(range(28),kk)),dtype=np.int8)
ranks=np.empty(len(combs),np.int8)
for s in range(0,len(combs),200000):
    sv=np.linalg.svd(G[combs[s:s+200000]],compute_uv=False); ranks[s:s+200000]=(sv>1e-8).sum(1)
print(kk,len(combs),np.unique(ranks,return_counts=True))
def hess(f,x,h=1e-4):
    n=24; H=np.zeros((n,n)); I=np.eye(n)*h
    for i in range(n):
        for j in range(i,n):
            H[i,j]=H[j,i]=(f(x+I[i]+I[j])-f(x+I[i]-I[j])-f(x-I[i]+I[j])+f(x-I[i]-I[j]))/(4*h*h)
    return H
Hd=[hess(lambda x,a=a,b=b: np.linalg.norm(x.reshape(8,3)[a]-x.reshape(8,3)[b]),X0) for a,b in pairs]
Hp=[hess(lambda x,f=f: planar(x,f),X0) for f in faces]
Pg=[planar_grad(X0,f) for f in faces]; Dg=[dist_grad(X0,*p) for p in pairs]
rigid_designs=[]
for d in combs[ranks<kk]:
    ids=list(map(int,d))
    Jm=np.array([Dg[i] for i in ids]+Pg+list(R0))
    u,s,vt=np.linalg.svd(Jm); r=(s>1e-8).sum(); left=u[:,r:]; ker=vt[r:].T
    # second-order: try each basis stress and random combos for definiteness
    found=False
    for t in range(max(1,3*left.shape[1])):
        lam=left@ (np.eye(left.shape[1])[t] if t<left.shape[1] else np.random.normal(size=left.shape[1]))
        Q=sum(lam[k]*Hd[ids[k]] for k in range(kk))+sum(lam[kk+j]*Hp[j] for j in range(6))
        ev=np.linalg.eigvalsh(ker.T@Q@ker)
        if ev.min()>1e-6 or ev.max()<-1e-6: found=True; break
    if found: rigid_designs.append(ids)
print('second-order rigid designs (one stress definite):',len(rigid_designs))
np.save(f'rig{kk}.npy',np.array(rigid_designs))
