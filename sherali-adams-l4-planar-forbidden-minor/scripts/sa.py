import itertools, numpy as np, sys
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
def build(n,r=4):
    subs=[()]+[T for k in range(1,r+1) for T in itertools.combinations(range(n),k)]
    idx={T:i for i,T in enumerate(subs)}
    rows=[]
    for S in itertools.combinations(range(n),r):
        for x in itertools.product([0,1],repeat=r):
            ones=[S[i] for i in range(r) if x[i]]; zeros=[S[i] for i in range(r) if not x[i]]
            # P(ones=1, zeros=0) = sum_{U subset zeros} (-1)^|U| y_{ones+U}
            row={}
            for k in range(len(zeros)+1):
                for U in itertools.combinations(zeros,k):
                    T=tuple(sorted(ones+list(U))); row[idx[T]]=row.get(idx[T],0)+(-1)**k
            rows.append(row)
    A=lil_matrix((len(rows),len(subs)))
    for i,row in enumerate(rows):
        for j,v in row.items(): A[i,j]=-v
    return subs,idx,A.tocsr()
def mapval(n,E,th,W):
    best=-1e18
    X=np.array(list(itertools.product([0,1],repeat=n)))
    v=X@th
    for (i,j),w in zip(E,W): v=v+w*X[:,i]*X[:,j]
    return v.max()
def lpval(n,E,th,W,M):
    subs,idx,A=M
    c=np.zeros(len(subs))
    for i in range(n): c[idx[(i,)]]-=th[i]
    for (i,j),w in zip(E,W): c[idx[(i,j)]]-=w
    beq=np.zeros((1,len(subs))); beq[0,0]=1
    res=linprog(c,A_ub=A,b_ub=np.zeros(A.shape[0]),A_eq=beq,b_eq=[1],bounds=[(None,None)]*len(subs),method='highs-ipm')
    return -res.fun
def test(n,E,trials=200,seed=0):
    rng=np.random.default_rng(seed); M=build(n); worst=0
    for t in range(trials):
        W=rng.normal(size=len(E))*rng.choice([1,3]); th=-W.sum()*0+rng.normal(size=n)
        # balance fields so frustration matters
        th=th - np.array([sum(w for (a,b),w in zip(E,W) if i in (a,b))/2 for i in range(n)])
        g=lpval(n,E,th,W,M)-mapval(n,E,th,W)
        worst=max(worst,g)
    return worst
if __name__=='__main__':
    K5=list(itertools.combinations(range(5),2))
    print('K5',test(5,K5,100))
    octa=[e for e in itertools.combinations(range(6),2) if e not in [(0,1),(2,3),(4,5)]]
    print('octa',test(6,octa,100))
