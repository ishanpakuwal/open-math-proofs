import numpy as np, random
rng=np.random.default_rng(1)
worst=(1,None)
for trial in range(200000):
    n=rng.integers(2,7); k=rng.uniform(0,2) if trial%3 else 2.0
    lam=np.exp(rng.uniform(-3,3,n))*rng.choice([-1,1],n)
    ok=True
    for i in range(n):
        for j in range(n):
            if abs(lam[i]/lam[j]+lam[j]/lam[i]+k)<k+2-1e-12: ok=False
    if not ok: continue
    A=np.outer(lam,lam)/(lam[:,None]**2+lam[None,:]**2+k*np.outer(lam,lam))
    e=np.linalg.eigvalsh(A)[0]
    if e<worst[0]: worst=(e,(k,lam))
print(worst)
