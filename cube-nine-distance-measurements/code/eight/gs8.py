import numpy as np, warnings; warnings.filterwarnings('ignore')
from scipy.optimize import least_squares
from setup import V, X0, faces, planar
from find import convex_margin
D=[(0,1),(0,2),(1,6),(1,7),(3,4),(3,5),(3,6)]
def res(x):
    P=x.reshape(8,3)
    r=[np.sum((P[i]-P[j])**2)-np.sum((V[i]-V[j])**2) for i,j in D]
    r.append((P[0]-P[4])@(P[7]-P[4]))
    r+= [planar(x,f) for f in faces]
    r+= [*P[0], P[1][1], P[1][2], P[2][2]]   # gauge: P0=0, P1 on x-axis, P2 in xy-plane
    return np.array(r)
rng=np.random.default_rng(11); st=dict(sol=0,nc=0,ncc=0); best=-9; keep=[]
for t in range(3000):
    x0=X0+rng.normal(0,rng.choice([0.3,0.6,1.2]),24)
    s=least_squares(res,x0,xtol=1e-15,ftol=1e-15,gtol=1e-15,max_nfev=2000)
    if np.abs(s.fun).max()<1e-10:
        st['sol']+=1; P=s.x.reshape(8,3)
        Dx=np.array([np.linalg.norm(P[i]-P[j]) for i in range(8) for j in range(i+1,8)])
        D0=np.array([np.linalg.norm(V[i]-V[j]) for i in range(8) for j in range(i+1,8)])
        if np.abs(Dx-D0).max()>1e-4:
            st['nc']+=1; m=convex_margin(s.x); best=max(best,m)
            if m>1e-6: st['ncc']+=1; keep.append(s.x)
print(st,'best convex margin of non-congruent',best)
np.save('gs8_convex.npy',np.array(keep))
