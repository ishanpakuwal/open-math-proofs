# Exact check: for (r,p), the system  w_kl>=0 (k!=l, k,l=1..p), row/col sums m_k, sum_kl w_kl E_i(k)E_i(l) = -v_i^2 (i=1..p)
# is infeasible. (W_00=1 contributes v_i^2; W_kk=0, W_0l=0 proven separately.)
# Phase-I simplex in exact rationals; returns certificate y with y^T A >= 0 ... we verify Farkas directly.
import sys
from fractions import Fraction as F
from math import comb
def E(r,p,i,k): return sum((-1)**j*comb(k,j)*comb(p-k,i-j)*comb(r-p-k,i-j) for j in range(i+1))
def system(r,p):
    K=p+1; m=[comb(r,k)-comb(r,k-1) for k in range(1,K)]
    pairs=[(k,l) for k in range(1,K) for l in range(1,K) if k!=l]
    rows=[];rhs=[]
    for k in range(1,K):
        rows.append([1 if a==k else 0 for a,b in pairs]); rhs.append(m[k-1])
    for l in range(1,K-1):  # drop one column-sum (redundant with total)
        rows.append([1 if b==l else 0 for a,b in pairs]); rhs.append(m[l-1])
    for i in range(1,K):
        rows.append([E(r,p,i,a)*E(r,p,i,b) for a,b in pairs]); rhs.append(-E(r,p,i,0)**2)
    return rows,rhs,pairs
def phase1(A,b):
    # min sum of artificials s.t. A x + s = b (b>=0), x,s>=0. Exact tableau, Bland's rule.
    mrows=len(A); n=len(A[0])
    A=[[F(x) for x in row] for row in A]; b=[F(x) for x in b]
    flip=[1]*mrows
    for i in range(mrows):
        if b[i]<0: A[i]=[-x for x in A[i]]; b[i]=-b[i]; flip[i]=-1
    T=[A[i]+[F(1) if j==i else F(0) for j in range(mrows)]+[b[i]] for i in range(mrows)]
    basis=[n+i for i in range(mrows)]
    N=n+mrows
    cost=[F(0)]*n+[F(1)]*mrows
    while True:
        # reduced costs
        z=[cost[j]-sum(cost[basis[i]]*T[i][j] for i in range(mrows)) for j in range(N)]
        ent=next((j for j in range(N) if z[j]<0),None)
        if ent is None: break
        best=None
        for i in range(mrows):
            if T[i][ent]>0:
                ratio=T[i][-1]/T[i][ent]
                if best is None or ratio<best[0] or (ratio==best[0] and basis[i]<basis[best[1]]): best=(ratio,i)
        i=best[1]; piv=T[i][ent]; T[i]=[x/piv for x in T[i]]
        for k in range(mrows):
            if k!=i and T[k][ent]!=0:
                f=T[k][ent]; T[k]=[a-f*c for a,c in zip(T[k],T[i])]
        basis[i]=ent
    obj=sum(cost[basis[i]]*T[i][-1] for i in range(mrows))
    z=[cost[j]-sum(cost[basis[i]]*T[i][j] for i in range(mrows)) for j in range(N)]
    y=[1-z[n+i] for i in range(mrows)]
    return obj,y,flip

def certify(r,p):
    A,b,pairs=system(r,p)
    obj,y,flip=phase1(A,b)
    if obj<=0: return None
    y=[yi*fl for yi,fl in zip(y,flip)]   # certificate for original (unflipped) system
    # verify: y.A_j <= 0 for all j, y.b > 0
    for j in range(len(A[0])):
        assert sum(y[i]*A[i][j] for i in range(len(A)))<=0
    assert sum(y[i]*b[i] for i in range(len(A)))>0
    return y

# ---------------------------------------------------------------------------
import itertools, sys
def theorem_A_applies(r,p):
    q=min(p,r-p)
    return q<=1 or r>=3*q-1
def brute_force(r,p):
    S=[frozenset(c) for c in itertools.combinations(range(r),p)]; N=len(S)
    I=[[len(a&b) for b in S] for a in S]
    f=[-1]*N; used=[False]*N
    def dfs(x):
        if x==N: return True
        for y in range(N):
            if used[y]: continue
            if all(I[f[z]][y]!=I[z][x] for z in range(x)):
                f[x]=y; used[y]=True
                if dfs(x+1): return True
                used[y]=False
        f[x]=-1; return False
    f[0]=0; used[0]=True   # the Johnson scheme is vertex-transitive
    return dfs(1)
if __name__=="__main__":
    P0=int(sys.argv[1]) if len(sys.argv)>1 else 8
    print("1. Direct search for a bijection that fixes no intersection (should find none):")
    for r,p in [(4,2),(5,2),(6,2),(6,3),(7,3)]:
        print("   (r,p)=(%d,%d):"%(r,p), "FOUND (counterexample!)" if brute_force(r,p) else "none")
    print("2. Middle band 2p <= r <= 3p-2, exact rational Farkas certificates, p <= %d:"%P0)
    fails=[]
    for p in range(2,P0+1):
        for r in range(2*p,3*p-1):
            y=certify(r,p)
            print("   (r,p)=(%d,%d): %s"%(r,p,"certificate verified exactly" if y else "LP relaxation FEASIBLE (no certificate)"))
            if not y: fails.append((r,p))
    print("   failures:",fails)
    print("3. Theorem A covers every (r,p) with r>=3p-1 or r<=(3p+1)/2; together with 2., every pair with min(p,r-p) <= %d is settled."%P0 if not fails else "")
