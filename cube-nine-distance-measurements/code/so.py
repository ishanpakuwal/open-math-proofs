import numpy as np, itertools
from setup import *
D0=np.array([np.linalg.norm(V[i]-V[j]) for i,j in pairs]); R0=rigid(X0)
def funcs(ids):
    fs=[]
    for i in ids:
        a,b=pairs[i]; fs.append(lambda x,a=a,b=b: np.linalg.norm(x.reshape(8,3)[a]-x.reshape(8,3)[b]))
    for f in faces: fs.append(lambda x,f=f: planar(x,f))
    return fs
def hess(f,x,h=1e-4):
    n=24; H=np.zeros((n,n)); I=np.eye(n)*h
    for i in range(n):
        for j in range(i,n):
            H[i,j]=H[j,i]=(f(x+I[i]+I[j])-f(x+I[i]-I[j])-f(x-I[i]+I[j])+f(x-I[i]-I[j]))/(4*h*h)
    return H
Hd={}
def hd(i):
    if i not in Hd:
        a,b=pairs[i]; Hd[i]=hess(lambda x: np.linalg.norm(x.reshape(8,3)[a]-x.reshape(8,3)[b]),X0)
    return Hd[i]
Hp=[hess(lambda x,f=f: planar(x,f),X0) for f in faces]
res={'definite':[],'indefinite':[],'semidef':[]}
for l in open('fall.txt'):
    ids=list(map(int,l.split()))
    Jm=np.array([dist_grad(X0,*pairs[i]) for i in ids]+[planar_grad(X0,f) for f in faces]+list(R0))
    u,s,vt=np.linalg.svd(Jm); r=(s>1e-8).sum()
    left=u[:,r:]   # left null vectors
    ker=vt[r:].T   # kernel
    if left.shape[1]!=1: res['semidef'].append((ids,'multi')); continue
    lam=left[:,0]
    Q=sum(lam[k]*hd(ids[k]) for k in range(9))+sum(lam[9+j]*Hp[j] for j in range(6))
    q=ker.T@Q@ker; ev=np.linalg.eigvalsh(q)
    tag='definite' if (ev.min()>1e-6 or ev.max()<-1e-6) else ('indefinite' if ev.min()<-1e-6 and ev.max()>1e-6 else 'semidef')
    res[tag].append((ids,np.round(ev,4).tolist()))
for k,v in res.items(): print(k,len(v))
for ids,ev in res['definite'][:10]: print([pairs[i] for i in ids],ev)
import pickle; pickle.dump(res,open('so.pkl','wb'))
