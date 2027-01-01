import numpy as np, sys
from scipy.linalg import solve_discrete_lyapunov as dlyap
rng=np.random.default_rng(int(sys.argv[1]))
def JG(K,A,B,Q,R,S0):
    Acl=A+B@K
    if np.max(np.abs(np.linalg.eigvals(Acl)))>=1-1e-10: return np.inf,None
    P=dlyap(Acl.T,Q+K.T@R@K); S=dlyap(Acl,S0)
    return np.trace(P@S0), 2*((R+B.T@P@B)@K+B.T@P@A)@S
def soft(x,t): return np.sign(x)*np.maximum(np.abs(x)-t,0)
def prox_grad(K,A,B,Q,R,S0,lam,it=4000):
    t=0.1
    f,g=JG(K,A,B,Q,R,S0)
    for i in range(it):
        while True:
            Kn=soft(K-t*g,t*lam); fn,gn=JG(Kn,A,B,Q,R,S0)
            if np.isfinite(fn) and fn<=f+np.sum(g*(Kn-K))+np.sum((Kn-K)**2)/(2*t)+1e-15: break
            t*=0.5
            if t<1e-14: return K,f+lam*np.abs(K).sum(),np.inf
        d=np.max(np.abs(Kn-K)); K,f,g=Kn,fn,gn; t=min(t*1.5,1.0)
        if d<1e-12: break
    return K,f+lam*np.abs(K).sum(),d
best=1
for trial in range(int(sys.argv[2])):
    n=int(sys.argv[3]); m=int(rng.integers(1,n+1))
    A=rng.normal(size=(n,n))*rng.uniform(0.3,1.6); B=rng.normal(size=(n,m))
    Q=np.eye(n); R=np.eye(m)*10**rng.uniform(-1.5,1.5); S0=np.eye(n)
    lam=10**rng.uniform(-1.5,1)
    mins=[]
    for s in range(30):
        K0=rng.normal(size=(m,n))*10**rng.uniform(-1,0.7)
        if not np.isfinite(JG(K0,A,B,Q,R,S0)[0]): continue
        K,F,d=prox_grad(K0,A,B,Q,R,S0,lam)
        if d>1e-9: continue
        if not any(np.max(np.abs(K-L))<1e-5 for L,_ in mins): mins.append((K,F))
    if len(mins)>best:
        best=len(mins)
        print('trial',trial,'n',n,'m',m,'lam',lam,'R',R[0,0],'#',len(mins)); print('A',A.tolist()); print('B',B.tolist())
        for K,F in sorted(mins,key=lambda t:t[1]): print(np.round(K,6).tolist(),F)
        sys.stdout.flush()
print('best',best)
