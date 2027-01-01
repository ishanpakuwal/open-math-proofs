import numpy as np, itertools, sys, pickle, warnings
warnings.filterwarnings('ignore')
from scipy.optimize import least_squares
from setup import *
from find import convex_margin
Dall=np.array([np.linalg.norm(V[i]-V[j]) for i,j in pairs])
r=pickle.load(open('so.pkl','rb'))['definite']
rng=np.random.default_rng(5)
for ids,_ in r:
    def res(x):
        P=x.reshape(8,3)
        return np.array([np.linalg.norm(P[pairs[i][0]]-P[pairs[i][1]])-Dall[i] for i in ids]+[planar(x,f) for f in faces])
    st={'nc':0,'ncc':0}; best=-9
    for t in range(1500):
        x0=X0+rng.normal(0,rng.choice([0.2,0.5,1.0]),24)
        s=least_squares(res,x0,xtol=1e-15,ftol=1e-15,gtol=1e-15)
        if np.abs(s.fun).max()<1e-11:
            P=s.x.reshape(8,3); Dx=np.array([np.linalg.norm(P[i]-P[j]) for i,j in pairs])
            if np.abs(Dx-Dall).max()>1e-3:
                st['nc']+=1; m=convex_margin(s.x); best=max(best,m if np.isfinite(m) else -9)
                if m>1e-6: st['ncc']+=1
    print([pairs[i] for i in ids],st,'best margin %.2e'%best,flush=True)
