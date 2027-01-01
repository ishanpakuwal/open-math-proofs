import numpy as np, itertools, sys, time
from setup import *
# tangent basis
Pg=np.array([planar_grad(X0,f) for f in faces])
u,s,vt=np.linalg.svd(Pg); K=vt[np.sum(s>1e-9):].T
Rk=K.T@rigid(X0).T; q,_=np.linalg.qr(Rk); Kc=K@(np.eye(K.shape[1])-q@q.T)
u2,s2,vt2=np.linalg.svd(Kc); T=u2[:,:np.sum(s2>1e-9)]
angles=[(i,j,k) for j in range(8) for i in range(8) for k in range(i+1,8) if i!=j and k!=j]
def ang(x,i,j,k):
    P=x.reshape(8,3); a=P[i]-P[j]; b=P[k]-P[j]
    return np.arctan2(np.linalg.norm(np.cross(a,b)),a@b)
def dist(x,i,j):
    P=x.reshape(8,3); return np.linalg.norm(P[i]-P[j])
def grad(f,x,h=1e-6):
    g=np.zeros(24)
    for k in range(24):
        e=np.zeros(24); e[k]=h; g[k]=(f(x+e)-f(x-e))/(2*h)
    return g
if __name__=='__main__':
  A=np.array([grad(lambda x,t=t: ang(x,*t),X0)@T for t in angles])
  G=np.array([grad(lambda x,p=p: dist(x,*p),X0)@T for p in pairs])
  np.save('A.npy',A); np.save('T.npy',T)
  print(len(angles),'angles; rank of all angles',np.linalg.matrix_rank(A,1e-7))
  combs=np.array(list(itertools.combinations(range(28),7)),dtype=np.int8)
  hits=[]; dep7=0; t0=time.time()
  An=(A*A).sum(1)
  for st in range(0,len(combs),50000):
      C=combs[st:st+50000]; M=np.transpose(G[C],(0,2,1))  # N,12,7
      Q,R=np.linalg.qr(M); d=np.abs(np.diagonal(R,axis1=1,axis2=2)).min(1)
      full=d>1e-7; dep7+=(~full).sum()
      AQ=np.einsum('ak,nkr->nar',A,Q[full]); res=An[None,:]-(AQ**2).sum(2)
      n,a=np.nonzero(res<1e-12)
      idx=np.nonzero(full)[0]
      for ni,ai in zip(n,a): hits.append((st+idx[ni],ai))
  print('7-sets dependent',dep7,'hits (7 indep dist + angle in span):',len(hits),time.time()-t0)
  np.save('hits7a.npy',np.array([[*combs[c],a] for c,a in hits],dtype=np.int16))
