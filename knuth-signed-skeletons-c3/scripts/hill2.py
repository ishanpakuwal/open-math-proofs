import numpy as np,sys,time
import os; exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'cnt.py')).read())
systems=load(); rng=np.random.default_rng(int(sys.argv[1]))
def pen(faces,P):
    r=count(faces,P)
    return 1e9 if r is None or r is False else r
for idx,(g,faces) in enumerate(systems):
    t0=time.time(); best=1e9; found=False; starts=0
    while time.time()-t0<55:
        starts+=1
        P=[(lambda n:(n/np.linalg.norm(n),rng.normal()))(rng.normal(size=3)) for _ in range(6)]
        p=pen(faces,P); T=1.0
        for step in range(600):
            sc=0.2*(1-step/600)+0.02
            Q=[(lambda n:(n/np.linalg.norm(n),d+sc*rng.normal()))(n+sc*rng.normal(size=3)) if rng.random()<0.4 else (n,d) for n,d in P]
            q=pen(faces,Q)
            if q<=p or rng.random()<np.exp(-(q-p)/T): P,p=Q,q
            T*=0.99
            if p==0: break
        best=min(best,p)
        if p==0: found=True; print("FOUND",idx,[(list(n),d) for n,d in P],flush=True); break
    print(idx,g,"starts",starts,"best penalty",best,"found",found,flush=True)
