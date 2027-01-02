import numpy as np
rng=np.random.default_rng(5)
def f(X,Y,V):
    px=V@X.T; py=V@Y.T
    D=np.linalg.norm(X[:,None]-Y[None],axis=2)**2
    return D[np.argsort(px,1),np.argsort(py,1)].mean(1)
def emb(P,d): return np.hstack([P,np.zeros((len(P),d-2))])
X4=np.array([[1,0],[0,1],[-1,0],[0,-1]],float); Y4=np.array([[2,1],[-1,2],[-2,-1],[1,-2]],float)
X3=np.array([[-2,-1],[-5,3],[3,-1]],float); Y3=np.array([[0,-1],[6,4],[0,7]],float)
for name,(X,Y) in {'sym4':(X4,Y4),'m3':(X3,Y3),'sym4+origin(M=6)':(np.vstack([X4,[[0,0],[0,0]]]),np.vstack([Y4,[[0,0],[0,0]]]))}.items():
  for d in (2,3,5):
    n=100000
    G=rng.standard_normal((n,d,d)); Q,R=np.linalg.qr(G); Q=Q*np.sign(np.diagonal(R,axis1=1,axis2=2))[:,None,:]
    Xe,Ye=emb(X,d),emb(Y,d)
    F=np.stack([f(Xe,Ye,Q[:,:,k]) for k in range(d)],1)  # columns of Haar Q are orthonormal
    orth=F.mean(1).var(); iid=F[:,0].var()/d
    print(name,d,'var f',round(F[:,0].var(),3),'orth/iid',round(orth/iid,3))
