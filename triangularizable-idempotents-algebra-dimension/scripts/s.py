import numpy as np, itertools
rng=np.random.default_rng(1)
def algdim(E,F,tol=1e-8):
    n=len(E); basis=[np.eye(n)]
    words=[np.eye(n)]
    span=np.eye(n).reshape(1,-1)
    frontier=[np.eye(n)]
    while frontier:
        new=[]
        for W in frontier:
            for G in (E,F):
                M=W@G
                cand=np.vstack([span,M.reshape(1,-1)])
                if np.linalg.matrix_rank(cand,tol=tol)>span.shape[0]:
                    span=cand; new.append(M)
        frontier=new
    return span.shape[0]
def rand_upper_idem(diag):
    # upper triangular idempotent with given 0/1 diagonal: F = S D S^-1, S unit upper triangular
    n=len(diag); S=np.eye(n)+np.triu(rng.normal(size=(n,n)),1)
    return S@np.diag(diag)@np.linalg.inv(S)
if __name__=="__main__":
    best={}
    for n in range(2,8):
        b=0
        for t in range(300):
            d1=rng.integers(0,2,n); d2=rng.integers(0,2,n)
            E=np.diag(d1).astype(float); F=rand_upper_idem(d2.astype(float))
            b=max(b,algdim(E,F))
        print(n,b,2*n-1)
    