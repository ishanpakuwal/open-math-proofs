import numpy as np, itertools
V=np.array([[v&1,(v>>1)&1,(v>>2)&1] for v in range(8)],float)
X0=V.flatten()
faces=[[v for v in range(8) if V[v,ax]==s] for ax in range(3) for s in (0,1)]
# order face vertices cyclically
def cyc(f):
    c=V[f].mean(0); ax=[a for a in range(3) if len(set(V[f][:,a]))==1][0]; o=[a for a in range(3) if a!=ax]
    return sorted(f,key=lambda v: np.arctan2(V[v,o[1]]-c[o[1]],V[v,o[0]]-c[o[0]]))
faces=[cyc(f) for f in faces]
pairs=list(itertools.combinations(range(8),2))
def planar(x,f):
    P=x.reshape(8,3); a,b,c,d=f; return np.linalg.det(np.array([P[b]-P[a],P[c]-P[a],P[d]-P[a]]))
def planar_grad(x,f,h=1e-7):
    g=np.zeros(24)
    for k in range(24):
        e=np.zeros(24); e[k]=h; g[k]=(planar(x+e,f)-planar(x-e,f))/(2*h)
    return g
def dist_grad(x,i,j):
    P=x.reshape(8,3); u=P[i]-P[j]; l=np.linalg.norm(u); g=np.zeros(24); g[3*i:3*i+3]=u/l; g[3*j:3*j+3]=-u/l; return g
def rigid(x):
    P=x.reshape(8,3); R=[]
    for k in range(3):
        g=np.zeros(24); g[k::3]=1; R.append(g)
    for k in range(3):
        e=np.zeros(3); e[k]=1; R.append(np.cross(e,P).flatten())
    return np.array(R)
if __name__=='__main__':
    Pg=np.array([planar_grad(X0,f) for f in faces]); print('planar rank',np.linalg.matrix_rank(Pg))
    A=np.vstack([Pg,rigid(X0)]); print('planar+rigid rank',np.linalg.matrix_rank(A))
    # tangent basis T: orthonormal basis of ker(Pg) orthogonal to rigid motions
    u,s,vt=np.linalg.svd(Pg); K=vt[np.sum(s>1e-9):].T  # ker Pg
    R=rigid(X0).T; R=R-K@(K.T@R)*0
    # project rigid onto ker and remove
    Rk=K.T@R; q,_=np.linalg.qr(Rk); Kc=K@(np.eye(K.shape[1])-q@q.T)
    u2,s2,vt2=np.linalg.svd(Kc); T=u2[:,:np.sum(s2>1e-9)]
    print('tangent dim',T.shape[1])
    G=np.array([dist_grad(X0,i,j)@T for i,j in pairs]); print('all distances rank',np.linalg.matrix_rank(G))
    np.save('G.npy',G)
