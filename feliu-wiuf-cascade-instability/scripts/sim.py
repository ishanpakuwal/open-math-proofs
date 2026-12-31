import pickle, numpy as np, sympy as sp
from scipy.integrate import solve_ivp
Jf,W,Bm,Lm,M,P,c,k=pickle.load(open('lyap.pkl','rb'))
names='E F1 F2 S0 P0 X1 X2 S1 P1 Y1 Y2'.split()
B=np.array(Bm.tolist(),float); L=np.array(Lm.tolist(),float); Mn=np.array(M.tolist(),float)
cv=np.array([float(c[n]) for n in names])
rk=['a1E','b1E','c1E','a2E','b2E','c2E','a1F','b1F','c1F','a2F','b2F','c2F']
reac=[('S0 E','X1'),('X1','S0 E'),('X1','S1 E'),('P0 S1','X2'),('X2','P0 S1'),('X2','P1 S1'),
      ('S1 F1','Y1'),('Y1','S1 F1'),('Y1','S0 F1'),('P1 F2','Y2'),('Y2','P1 F2'),('Y2','P0 F2')]
N=np.zeros((11,12)); bim=[]
for j,(l,r) in enumerate(reac):
    for s in l.split(): N[names.index(s),j]-=1
    for s in r.split(): N[names.index(s),j]+=1
    sps=[names.index(s) for s in l.split()]
    if len(sps)==2: bim.append((j,sps[0],sps[1],float(k[rk[j]])))
LN=L@N
def rhs(t,z):
    e=B@z; q=np.zeros(12)
    for j,a,b,kk in bim: q[j]=kk*e[a]*e[b]
    return Mn@z+LN@q
def jac(t,z):
    e=B@z; Dq=np.zeros((12,11))
    for j,a,b,kk in bim: Dq[j,a]+=kk*e[b]; Dq[j,b]+=kk*e[a]
    return Mn+LN@Dq@B
w,V=np.linalg.eig(Mn); i=np.argmax(w.real); v=V[:,i].real; v/=np.abs(v).max()
z0=1e-3*v
T=4e6
sol=solve_ivp(rhs,(0,T),z0,method='Radau',jac=jac,rtol=1e-9,atol=1e-12,dense_output=True,max_step=200)
ts=np.linspace(0,T,4001); Z=sol.sol(ts)
X=cv[:,None]+B@Z
np.save('sim.npy',np.vstack([ts,X]))
print(sol.status,sol.message)
for tt in [0,1e5,5e5,1e6,2e6,3e6,4e6]:
    idx=np.searchsorted(ts,tt); seg=slice(max(0,idx-40),idx+1)
    print(tt, 'S1 range', X[7,seg].min(), X[7,seg].max(), 'min conc', X[:,idx].min())
