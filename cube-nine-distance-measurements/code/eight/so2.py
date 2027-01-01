import numpy as np, sys, time
from setup import *
from mix import ang, dist, angles
# measurement list: 0..27 distances, 28.. angles
def hess(f,x,h=1e-4):
    n=24; H=np.zeros((n,n)); I=np.eye(n)*h
    for i in range(n):
        for j in range(i,n):
            H[i,j]=H[j,i]=(f(x+I[i]+I[j])-f(x+I[i]-I[j])-f(x-I[i]+I[j])+f(x-I[i]-I[j]))/(4*h*h)
    return H
def grad(f,x,h=1e-6):
    g=np.zeros(24)
    for k in range(24):
        e=np.zeros(24); e[k]=h; g[k]=(f(x+e)-f(x-e))/(2*h)
    return g
import os
if os.path.exists('HH.npz'):
    z=np.load('HH.npz'); H=z['H']; Gr=z['Gr']
else:
    fs=[(lambda x,p=p: dist(x,*p)) for p in pairs]+[(lambda x,t=t: ang(x,*t)) for t in angles]+[(lambda x,f=f: planar(x,f)) for f in faces]
    H=np.array([hess(f,X0) for f in fs]); Gr=np.array([grad(f,X0) for f in fs]); np.savez('HH.npz',H=H,Gr=Gr)
NP=28+len(angles); PL=list(range(NP,NP+6)); R0=rigid(X0)
def test(designs, nmeas, chunk=3000):
    out=[]
    for st in range(0,len(designs),chunk):
        D=designs[st:st+chunk]; N=len(D)
        rows=np.concatenate([D,np.tile(PL,(N,1))],1)   # N, nmeas+6
        Jm=np.concatenate([Gr[rows],np.tile(R0,(N,1,1))],1)   # N, nmeas+12, 24
        U,s,Vt=np.linalg.svd(Jm)
        r=(s>1e-7).sum(1)
        nrow=nmeas+12; ok=(r==nrow-1)   # exactly one stress
        lam=U[:,:,nrow-1][:,:nmeas+6]
        ker=Vt[:,r.min():,:] if False else None
        res=np.zeros(N,bool); mins=np.zeros(N); maxs=np.zeros(N)
        kd=24-(nrow-1)
        K=Vt[:,nrow-1:,:]  # N,kd,24
        Hs=H[rows]  # N,m,24,24
        Q=np.einsum('nm,nmij->nij',lam,Hs)
        Qk=np.einsum('nai,nij,nbj->nab',K,Q,K)
        ev=np.linalg.eigvalsh(Qk)
        sc=np.maximum(np.abs(ev).max(1),1e-2)
        defin=ok&((ev.min(1)>1e-5*sc)|(ev.max(1)<-1e-5*sc))
        degen=ok&(np.abs(ev).min(1)<1e-5*sc)
        for i in np.nonzero(defin)[0]: out.append(('def',D[i]))
        for i in np.nonzero(degen&~defin)[0]: out.append(('degen',D[i]))
    return out
if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='8d':
        import itertools
        G=np.load('G.npy')
        combs=np.array(list(itertools.combinations(range(28),8)),dtype=np.int16)
        rk=np.empty(len(combs),np.int8)
        for s0 in range(0,len(combs),200000):
            sv=np.linalg.svd(G[combs[s0:s0+200000]],compute_uv=False); rk[s0:s0+200000]=(sv>1e-8).sum(1)
        des=combs[rk==7]
        out=test(des,8)
        print('8 distances, rank 7:',len(des),'definite',sum(o[0]=='def' for o in out),'degenerate',sum(o[0]=='degen' for o in out))
        np.save('o8d.npy',np.array([o[1] for o in out if o[0]=='degen']))
    if mode=='7d1a':
        h=np.load('hits7a.npy').astype(np.int64); h[:,7]+=28
        a,b=int(sys.argv[2]),int(sys.argv[3]); h=h[a:b]
        t0=time.time(); out=test(h,8)
        d=[o[1] for o in out if o[0]=='def']; g=[o[1] for o in out if o[0]=='degen']
        print(a,b,'definite',len(d),'degenerate',len(g),time.time()-t0,flush=True)
        np.save(f'o7a_{a}.npy',np.array(d)); np.save(f'o7ag_{a}.npy',np.array(g))
    if mode=='show8':
        import itertools
        G=np.load('G.npy')
        combs=np.array(list(itertools.combinations(range(28),8)),dtype=np.int16)
        rk=np.empty(len(combs),np.int8)
        for s0 in range(0,len(combs),200000):
            sv=np.linalg.svd(G[combs[s0:s0+200000]],compute_uv=False); rk[s0:s0+200000]=(sv>1e-8).sum(1)
        des=combs[rk==7]
        out=test(des,8)
        D=[o[1] for o in out if o[0]=='def']
        for d in D[:42]:
            rows=list(d)+PL; Jm=np.vstack([Gr[rows],R0]); U,s,Vt=np.linalg.svd(Jm)
            lam=U[:,19][:14]; K=Vt[19:]; Q=sum(lam[m]*H[rows[m]] for m in range(14))
            print([pairs[i] for i in d], np.round(np.linalg.eigvalsh(K@Q@K.T),6), 's',np.round(s[-3:],8))
