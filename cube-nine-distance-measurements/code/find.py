import numpy as np, itertools, sys
from setup import *
reps=np.load('reps.npy'); k,nw=(int(sys.argv[1]),int(sys.argv[2])) if len(sys.argv)>2 else (0,1)
rng=np.random.default_rng(10+k)
D0=np.array([np.linalg.norm(V[i]-V[j]) for i,j in pairs])
R0=rigid(X0)
def F(x,ids,W,tgt):
    P=x.reshape(8,3)
    f=[np.linalg.norm(P[pairs[i][0]]-P[pairs[i][1]])-D0[i] for i in ids]
    f+=[planar(x,fc) for fc in faces]
    f+=list(R0@(x-X0)); f+=list(W@(x-X0)-tgt)
    return np.array(f)
def J(x,ids,W):
    rows=[dist_grad(x,*pairs[i]) for i in ids]+[planar_grad(x,fc) for fc in faces]+list(R0)+list(W)
    return np.array(rows)
def convex_margin(x):
    P=x.reshape(8,3); m=1e9
    for f in faces:
        a,b,c,d=f; nrm=np.cross(P[b]-P[a],P[c]-P[a]); nrm/=np.linalg.norm(nrm)
        others=[v for v in range(8) if v not in f]; cen=P.mean(0)
        sgn=np.sign((cen-P[a])@nrm)
        m=min(m,min(sgn*(P[v]-P[a])@nrm for v in others))
    return m
def attempt(ids):
    ns=24-(len(ids)+12)
    for eps in (0.02,0.005,0.001):
        for t in range(12):
            W=rng.normal(size=(ns,24)); W/=np.linalg.norm(W,axis=1)[:,None]; tgt=np.zeros(ns); tgt[0]=eps
            x=X0+eps*W[0]; ok=False
            for it in range(40):
                f=F(x,ids,W,tgt)
                if np.abs(f).max()<1e-13: ok=True; break
                try: dx=np.linalg.solve(J(x,ids,W),-f)
                except np.linalg.LinAlgError: break
                x=x+dx
                if np.abs(dx).max()>0.3: break
            if not ok: continue
            sv=np.linalg.svd(J(x,ids,W),compute_uv=False)
            if sv[-1]<1e-5: continue
            Dx=np.array([np.linalg.norm(x.reshape(8,3)[i]-x.reshape(8,3)[j]) for i,j in pairs])
            if np.abs(Dx-D0).max()<1e-5: continue
            if convex_margin(x)<1e-3: continue
            return x
    return None
if __name__=="__main__":
    out=open(f'c_{k}.txt','w'); fail=open(f'f_{k}.txt','w')
    for j,d in enumerate(reps):
        if j%nw!=k: continue
        x=attempt(list(d))
        if x is None: fail.write(' '.join(map(str,d))+'\n')
        else: out.write(' '.join(map(str,d))+' | '+' '.join(repr(float(v)) for v in x)+'\n')
        out.flush(); fail.flush()
