# numerical maximisation of Definition 3.1 seminorms (true values) for A,B
import numpy as np
from scipy.optimize import minimize
from scipy.linalg import expm
A=np.array([[13+8j,-7+15j,-3+24j],[3+3j,1+8j,-6+21j],[-6-13j,0-22j,30-5j]])
B=np.array([[-9-24j,-9-8j,-10-17j],[-10+3j,-26-11j,9-17j],[-21-3j,-6+18j,39+7j]])
n=3; rng=np.random.default_rng(0)
def U_(p):
    H=np.zeros((n,n),complex); iu=np.triu_indices(n,1)
    H[iu]=p[:3]+1j*p[3:6]; H=H-H.conj().T; H+=np.diag(1j*p[6:9]); return expm(H)
w=np.exp(2j*np.pi/3)
def M3(p): X=U_(p[:9]); return np.exp(1j*p[9])*X@np.diag([1,w,w*w])@X.conj().T
def M1(p): X=U_(p[:9]); return np.outer(X[:,0],X[:,1].conj())
def T2(V,U,ang,ph):
    N=U.conj().T@V
    # tr(TN)= a N11 - conj(b) N21 + b N12 + conj(a) N22 ; unknowns ar,ai,br,bi
    rows=[]
    for part in (np.real,np.imag):
        f=lambda ar,ai,br,bi: (ar+1j*ai)*N[0,0]-(br-1j*bi)*N[1,0]+(br+1j*bi)*N[0,1]+(ar-1j*ai)*N[1,1]
        rows.append([part(f(*e)) for e in np.eye(4)])
    _,_,Vt=np.linalg.svd(np.array(rows)); K=Vt[2:]          # kernel basis (2 vectors)
    v=np.cos(ang)*K[0]+np.sin(ang)*K[1]; v/=np.linalg.norm(v)
    a=v[0]+1j*v[1]; b=v[2]+1j*v[3]
    return np.exp(1j*ph)*np.array([[a,-np.conj(b)],[b,np.conj(a)]])
def M2(p):
    X=U_(p[:9]); Y=U_(p[9:18]); V=X[:,:2]; U=Y[:,:2]
    return V@T2(V,U,p[18],p[19])@U.conj().T
def best(Mat,f,dim):
    bb=-1e9
    for r in range(40):
        res=minimize(lambda p:-np.real(np.trace(Mat@f(p))),rng.normal(size=dim)*2,method='BFGS')
        if -res.fun>bb: bb=-res.fun; bp=res.x
    return bb,bp
out={}
for name,Mat in (('A',A),('B',B)):
    for k,f,dim in ((1,M1,9),(2,M2,20),(3,M3,10)):
        v,p=best(Mat,f,dim); out[(name,k)]=p
        Mx=f(p); print(name,k,"value",v,"trace",abs(np.trace(Mx)),"sv",np.round(np.linalg.svd(Mx,compute_uv=False),6),flush=True)
np.save('def31_params.npy',out,allow_pickle=True)
