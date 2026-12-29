import numpy as np, itertools
# weighted clusters on the line; exact global min by enumerating orders (quadratic on each order cone)
def solve(m,d):
    k=len(m); best=(9e99,)
    W=np.array([[m[i]*m[j]/d[i][j]**2 if i!=j else 0 for j in range(k)] for i in range(k)])
    P=np.array([[m[i]*m[j]/d[i][j] if i!=j else 0 for j in range(k)] for i in range(k)])
    L=np.diag(W.sum(1))-W; L[0]=0; L[0,0]=1
    for pi in itertools.permutations(range(k)):
        r=np.empty(k); r[list(pi)]=range(k)
        S=np.sign(r[:,None]-r[None,:]); b=(P*S).sum(1); b[0]=0
        x=np.linalg.solve(L,b)
        A=abs(x[:,None]-x[None,:]); D=np.array(d,float); np.fill_diagonal(D,1)
        E=(np.outer(m,m)*(A/D-1)**2)[np.triu_indices(k,1)].sum()
        if E<best[0]-1e-12: best=(E,x,pi)
    return best
def inst(dl,ep,M,k,g=1,ob=None):
    # 0 centre, 1 A, 2 B, 3 o, 4 o'
    a=1-dl; s=dl+ep; ob=ob or 1
    d=[[0,a,a,1,1],[a,0,1,s,1],[a,1,0,1,s],[1,s,1,0,1],[1,1,s,1,0]]
    return [M,k,k,g,g],d
res=[]
for dl in (.05,.1,.15,.2,.3,.4,.5):
  for ep in (.05,.1,.2,.3,.5):
    if dl+ep>1: continue
    for M in (1,3,10,30,100):
      m,d=inst(dl,ep,M,1,1e-4)
      E,x,pi=solve(m,d); res.append((x.max()-x.min(),dl,ep,M,x.round(3).tolist()))
res.sort(key=lambda t:-t[0]); print(*res[:6],sep="\n")
