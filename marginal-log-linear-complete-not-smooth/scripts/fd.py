import mpmath as mp, itertools
mp.mp.dps=40
X=list(itertools.product([0,1],repeat=3))
def lam(qv,L,M):
    pm={}
    for x,v in zip(X,qv):
        k=tuple(x[i] for i in M); pm[k]=pm.get(k,0)+v
    return sum(mp.mpf(1)/2**len(M)*(-1)**sum(k[M.index(i)] for i in L)*mp.log(v) for k,v in pm.items())
P=[((0,),(0,)),((1,),(1,2)),((2,),(0,1,2)),((0,1),(0,1)),((0,2),(0,2)),((1,2),(1,2)),((0,1,2),(0,1,2))]
def det(q7):
    qv=[mp.mpf(x) for x in q7]+[mp.mpf(1)]
    J=mp.matrix(7,7)
    for r,(L,M) in enumerate(P):
        for c in range(7):
            f=lambda t: lam(qv[:c]+[qv[c]+t]+qv[c+1:],L,M)
            J[r,c]=mp.diff(f,0)
    return mp.det(J)
print(det([0.983507663275251, 0.7744734341496258, 1.0895652316201137, 0.7839148318903648, 0.8876664525015417, 0.7671635283387765, 0.8627245601754726]))
print(det([2.2629326313312035, 0.0068953995912093185, 0.002245085330966935, 0.47070299941188004, 0.1268910053317978, 0.024276244133980555, 0.23498342359409427]))
