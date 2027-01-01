import numpy as np, sys
from setup import faces
from find import convex_margin
def build(p,root,phi,c1,c2):
    a,b,c=p; e1=np.array([1.,0,0]); e2=np.array([0,1.,0])
    if abs(c)<1e-12: return None
    k=(1-a-b)/c; A=2+k*k; disc=4+4*A
    s=(2+(1 if root else -1)*np.sqrt(disc))/(2*A); t=s*k
    O=np.array([s,s,t]); r=O-p
    u=np.cross(r,[0.3,0.5,0.7]); u/=np.linalg.norm(u); w=np.cross(r,u); w/=np.linalg.norm(w)
    n=np.cos(phi)*u+np.sin(phi)*w
    pts=[]
    for m,ch in ((np.cross(e1,p),c1),(np.cross(p,e2),c2)):
        d=np.cross(n,m); nd=np.linalg.norm(d)
        if nd<1e-12: return None
        d/=nd; q=p-O  # |q+lam d|=1
        B=q@d; C=q@q-1; D=B*B-C
        if D<0: return None
        lam=-B+(1 if ch else -1)*np.sqrt(D); pts.append(p+lam*d)
    P1,P2=pts
    # vertex 4: z=0, plane(0,1,5), plane(0,2,6)
    n1=np.cross(P1-O,e1-O); n2=np.cross(P2-O,e2-O)
    M=np.array([[0,0,1.],n1,n2]); 
    if abs(np.linalg.det(M))<1e-12: return None
    P4=np.linalg.solve(M,[0,n1@O,n2@O])
    X=np.zeros((8,3)); X[0]=O;X[1]=P1;X[2]=P2;X[3]=p;X[4]=P4;X[5]=e1;X[6]=e2;X[7]=0
    return X
if __name__=='__main__':
    rng=np.random.default_rng(int(sys.argv[1])); N=int(sys.argv[2])
    best=-9; cnt=0; bestX=None
    for it in range(N):
        p=rng.normal(size=3); p/=np.linalg.norm(p)
        phi=rng.uniform(0,np.pi)
        for root in (0,1):
          for c1 in (0,1):
            for c2 in (0,1):
              X=build(p,root,phi,c1,c2)
              if X is None: continue
              m=convex_margin(X.ravel())
              if m>best: best=m; bestX=X; bp=(p,root,phi,c1,c2)
              if m>1e-9: cnt+=1
    print('convex',cnt,'best',best); print(bp); print(np.round(bestX,4))
