import numpy as np, sys
exec("from scipy.linalg import solve_discrete_lyapunov as dlyap\nimport numpy as np\n"+"def JG"+open('pg.py').read().split("def JG")[1].split("best=1")[0])
rng=np.random.default_rng(0)
P=np.roll(np.eye(3),1,axis=0)
def circ(c): return np.array([np.roll(c,i) for i in range(3)])
res=[]
for alpha in [0.6,0.9,1.1]:
  for beta in [0.2,0.4,-0.3]:
    for r in [0.1,1,10]:
      for lam in [0.3,1,3,10]:
        A=circ([alpha,beta,beta]); B=np.eye(3); n=3
        if np.max(np.abs(np.linalg.eigvals(A)))>1.9: continue
        mins=[]
        for s in range(25):
            K0=rng.normal(size=(3,3))*rng.uniform(0.1,1.5)-A*rng.uniform(0,1)
            if not np.isfinite(JG(K0,A,B,np.eye(3),np.eye(3)*r,np.eye(3))[0]): continue
            K,F,d=prox_grad(K0,A,B,np.eye(3),np.eye(3)*r,np.eye(3),lam,it=20000)
            if d>1e-9: continue
            if not any(np.max(np.abs(K-L))<1e-4 for L,_ in mins): mins.append((K,F))
        mins.sort(key=lambda t:t[1])
        Fmin=mins[0][1]
        nglob=sum(1 for K,F in mins if F<Fmin+1e-7)
        sym=np.max(np.abs(P@mins[0][0]@P.T-mins[0][0]))
        print(alpha,beta,r,lam,'#loc',len(mins),'#glob',nglob,'asym',round(sym,4),'F',round(Fmin,5)); sys.stdout.flush()
        if len(mins)>=3 and sym>1e-4:
            for K,F in mins[:6]: print('   ',K.round(5).tolist(),F)
