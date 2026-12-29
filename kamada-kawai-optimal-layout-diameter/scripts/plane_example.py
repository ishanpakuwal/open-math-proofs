import numpy as np
from scipy.optimize import minimize
v=[0.0022209552970941845,0.0017163649234731215,0.004390643416050382,0.05292717696046284,0.0007245497709697111,1.7485617425281488e-05,0.10838986564932675,0.00166889843978784]
eta,al,de,b,h,mu,nu,g=v
P=np.array([[0,0],[-(1-eta),al],[-(1-eta),-al],[h,b],[h,-b]]); M=np.array([1,mu/2,mu/2,nu/2,nu/2])
d=np.array([1,de,de,1,1]); e=np.array([1,1,1,1-g,1-g]); D=np.linalg.norm(P[:,None]-P[None],axis=2)
full=np.zeros((7,7)); full[:5,:5]=D; full[5,:5]=full[:5,5]=d; full[6,:5]=full[:5,6]=e; full[5,6]=full[6,5]=1
print("max",full.max(),"triangle slack",min(full[i,k]+full[k,j]-full[i,j] for i in range(7) for j in range(7) for k in range(7) if len({i,j,k})==3))
def f(x,d): return M@(np.linalg.norm(x-P,axis=1)/d-1)**2
rng=np.random.default_rng(5); R=[]
for dd in (d,e):
    c=[]
    for _ in range(120):
        x=rng.uniform(-1.6,1.6,2)
        s=minimize(f,x,args=(dd,),method='Nelder-Mead',options=dict(xatol=1e-11,fatol=1e-17,maxiter=4000)); c.append((s.fun,*s.x))
    c.sort(); R.append(c[0]); u=[c[0]]
    for z in c:
        if min(np.hypot(z[1]-w[1],z[2]-w[2]) for w in u)>1e-4: u.append(z)
    print("local minima",[tuple(float('%.8g'%q) for q in z) for z in u[:5]])
print("distance",np.hypot(R[0][1]-R[1][1],R[0][2]-R[1][2]))
