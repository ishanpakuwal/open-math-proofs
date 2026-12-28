import itertools, random, numpy as np, cvxpy as cp, sys
def gamma1(D):
    m=len(D); best=np.inf
    for r in range(1,m):
        for A in itertools.combinations(range(m),r):
            if 0 not in A: continue
            B=[i for i in range(m) if i not in A]
            mu=cp.Variable(len(A)); nu=cp.Variable(len(B))
            xi=cp.hstack([0]*0+[mu,-nu])
            idx=list(A)+B; Dp=D[np.ix_(idx,idx)]
            # -xi^T D xi is convex on sum-zero; use PSD form via -D projected
            P=np.eye(m)-np.ones((m,m))/m; Q=-P@Dp@P; Q=(Q+Q.T)/2
            w,V=np.linalg.eigh(Q); w=np.clip(w,0,None); L=V@np.diag(np.sqrt(w))
            obj=cp.sum_squares(L.T@xi)/2
            pr=cp.Problem(cp.Minimize(obj),[mu>=0,nu>=0,cp.sum(mu)==1,cp.sum(nu)==1])
            pr.solve(solver=cp.CLARABEL)
            best=min(best,pr.value)
    return best
def run(n,trials,wmax,seed):
    random.seed(seed)
    for _ in range(trials):
        W=[random.randint(1,wmax) for _ in range(n)]
        Bh=np.array([[random.randint(0,1) for _ in range(n)] for _ in range(n)])
        d=round(np.linalg.det(Bh))
        if d==0: continue
        X=np.vstack([np.zeros(n),Bh*np.array(W)])
        D=np.abs(X[:,None,:]-X[None,:,:]).sum(2)
        g=gamma1(D); N=np.prod(W)*d*d/g
        print(W,d,round(g,6),round(N,5),"INT" if abs(N-round(N))<1e-4 else "NON",flush=True)
if __name__=="__main__": run(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
