import numpy as np
from scipy.special import digamma
rng=np.random.default_rng(1)
th=np.concatenate([np.linspace(-40,40,1601)])
T=np.array([0,1,2.])
def ED(P,M):
    lq=np.log(np.array([1,M,1.]))[None,:]+th[:,None]*T[None,:]; lq-=np.logaddexp.reduce(lq,axis=1)[:,None]
    PL=np.where(P>0,P*np.log(np.maximum(P,1e-300)),0).sum(1)
    out=[]
    for c in range(0,len(P),20000):
        X=P[c:c+20000]; out.append(PL[c:c+20000]-(X@lq.T).max(1))
    d=np.concatenate(out); return d.mean(), d.std()/np.sqrt(len(d))
part=lambda a:(2/3)*(digamma(a+1)-digamma(2*a+1)+np.log(2))
for a in [0.1,0.2,0.3,0.4,0.45,0.5,0.6]:
    P=rng.dirichlet([a]*3,size=200000)
    best=min((ED(P,M)+(M,)) for M in [1,1.5,2,2.5,3,4,6,10])
    print(a,"E-fam %.4f±%.4f (M=%s)  partition %.4f"%(best[0],best[1],best[2],part(a)))
