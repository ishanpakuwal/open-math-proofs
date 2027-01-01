import numpy as np, sys
from scipy.stats import ortho_group
f=lambda U: np.abs(U).sum()
def best_rot(x):  # x: 2 x d rows; minimise ||R(a)x||_1 over a; candidates where some entry zero
    cands=[0.0]
    for k in range(x.shape[1]):
        a0=np.arctan2(x[1,k],x[0,k])  # rotate so that second row zero or first row zero
        for s in [0,np.pi/2]:
            cands.append(-a0+s); cands.append(np.pi/2-a0+s)
    best=None
    for a in cands:
        R=np.array([[np.cos(a),-np.sin(a)],[np.sin(a),np.cos(a)]]); v=np.abs(R@x).sum()
        if best is None or v<best[0]-1e-15: best=(v,R)
    return best
def descend(U,side='left',iters=2000):
    d=U.shape[0]
    for it in range(iters):
        improved=False; bestgain=0; bestmove=None
        for i in range(d):
            for j in range(i+1,d):
                for sd in ['L','R']:
                    x = U[[i,j],:] if sd=='L' else U[:,[i,j]].T
                    v,R=best_rot(x)
                    gain=np.abs(x).sum()-v
                    if gain>bestgain+1e-13: bestgain=gain; bestmove=(i,j,sd,R)
        if bestmove is None: break
        i,j,sd,R=bestmove
        if sd=='L': U[[i,j],:]=R@U[[i,j],:]
        else: U[:,[i,j]]=(R@U[:,[i,j]].T).T
    return U
d=int(sys.argv[1]); N=int(sys.argv[2])
rng=np.random.default_rng(1); vals=[]
for n in range(N):
    U=ortho_group.rvs(d,random_state=rng)
    U=descend(U)
    vals.append(round(f(U),6))
from collections import Counter
print(Counter(vals).most_common(10))
