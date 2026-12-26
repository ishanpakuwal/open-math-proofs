# check (i) Moebius distance formula in R^3 and (ii) s(x,y) = tau*sup_W |e1+aW|/(|e1+aY|+|Y-W|), Y=T_x(y)
import numpy as np
rng=np.random.default_rng(5)
def T(z,x):  # Moebius self-map of B^n sending x to 0
    xz=np.dot(x,z); nx=np.dot(x,x); nz=np.dot(z,z)
    return ((1-nx)*(z-x) - (nz-2*xz+nx)*x)/(1-2*xz+nx*nz)
e1=np.array([1.,0,0])
for _ in range(5):
    a=rng.random(); x=a*e1
    P,Q=[v/np.linalg.norm(v)*rng.random()**(1/3) for v in rng.normal(size=(2,3))]
    p,q=T(P,-x),T(Q,-x)
    print('dist formula', np.linalg.norm(p-q), (1-a*a)*np.linalg.norm(P-Q)/(np.linalg.norm(e1+a*P)*np.linalg.norm(e1+a*Q)), ' T(-x) maps 0 to x:',np.allclose(T(np.zeros(3),-x),x))
# s check
def sph(N):
    v=rng.normal(size=(N,3)); return v/np.linalg.norm(v,axis=1)[:,None]
S=sph(400000)
for _ in range(5):
    a=rng.random(); x=a*e1; y=rng.normal(size=3); y=y/np.linalg.norm(y)*rng.random()**(1/3)
    s=np.linalg.norm(x-y)/(np.linalg.norm(x-S,axis=1)+np.linalg.norm(y-S,axis=1)).min()
    Y=T(y,x); tau=np.linalg.norm(Y)
    g=(np.linalg.norm(e1+a*S,axis=1)/(np.linalg.norm(e1+a*Y)+np.linalg.norm(Y-S,axis=1))).max()
    print('s',s,' tau*sup',tau*g, ' lower bound psi',tau*(1+a)/(2+tau-a*tau))
