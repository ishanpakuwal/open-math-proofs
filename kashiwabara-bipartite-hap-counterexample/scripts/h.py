import numpy as np, random, sys, itertools
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
def graph(kind,k):
    if kind=='prism':
        E=[(i,(i+1)%k) for i in range(k)]+[(k+i,k+(i+1)%k) for i in range(k)]+[(i,k+i) for i in range(k)]
        return 2*k,E,3
    if kind=='kkk':
        return 2*k,[(i,k+j) for i in range(k) for j in range(k)],k
    if kind=='K':
        n=k; return n,[(i,j) for i in range(n) for j in range(i+1,n)],n-1
def build(n,E,r,P):
    # vars x[e,d] only allowed ones
    var=[(ei,d) for ei,(u,v) in enumerate(E) for d in range(r) if P[u][d]!=P[v][d]]
    if not var: return None
    idx={x:i for i,x in enumerate(var)}
    rows=[]
    for ei in range(len(E)):
        row=np.zeros(len(var)); 
        for d in range(r):
            if (ei,d) in idx: row[idx[(ei,d)]]=1
        rows.append(row)
    for v in range(n):
        for d in range(r):
            row=np.zeros(len(var))
            for ei,(a,b) in enumerate(E):
                if v in (a,b) and (ei,d) in idx: row[idx[(ei,d)]]=1
            rows.append(row)
    A=np.array(rows); b=np.ones(len(rows))
    return A,b,len(var)
def test(n,E,r,P):
    B=build(n,E,r,P)
    if B is None: return None
    A,b,m=B
    lp=linprog(np.zeros(m),A_eq=A,b_eq=b,bounds=(0,1),method='highs')
    if lp.status!=0: return 'lpinf'
    ip=milp(np.zeros(m),constraints=LinearConstraint(A,b,b),integrality=np.ones(m),bounds=Bounds(0,1))
    return 'ok' if ip.status==0 else 'COUNTER'
kind=sys.argv[1]; k=int(sys.argv[2]); T=int(sys.argv[3]); random.seed(int(sys.argv[4]))
n,E,r=graph(kind,k); cnt={}
for t in range(T):
    P=[[random.randint(0,1) for d in range(r)] for v in range(n)]
    # balance each day: n/2 home
    for d in range(r):
        hs=random.sample(range(n),n//2)
        for v in range(n): P[v][d]=1 if v in hs else 0
    res=test(n,E,r,P); cnt[res]=cnt.get(res,0)+1
    if res=='COUNTER': print('COUNTER',P,flush=True); break
print(kind,k,cnt)
