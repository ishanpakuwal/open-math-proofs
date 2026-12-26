# Numerical check of the Tverberg witness for Rauh's Conjecture (D_{N,k} >= log ceil(N/(k+1))).
# For random sufficient statistics (points in R^k) and random reference measures:
#  1. find a Tverberg partition into c=ceil(N/(k+1)) parts and a common point t (LP);
#  2. compute Qbar in E with mean t (convex dual, Newton);
#  3. for each part T_j build P_j on T_j with mean t (LP), check D(P_j||E)=D(P_j||Qbar)
#     by recomputing the projection of P_j, and check max_j D(P_j||E) >= log c.
import itertools, math, numpy as np
from scipy.optimize import linprog, minimize
rng=np.random.default_rng(1)
def partitions(n,c):
    def rec(i,parts):
        if i==n:
            if len(parts)==c: yield [list(p) for p in parts]
            return
        for p in parts:
            p.append(i); yield from rec(i+1,parts); p.pop()
        if len(parts)<c:
            parts.append([i]); yield from rec(i+1,parts); parts.pop()
    yield from rec(0,[])
def common_point(A,parts,k):
    # variables: weights w_x (x in all), t in R^k ; for each part sum_{x in part} w_x =1, sum w_x A_x = t
    N=A.shape[0]; nv=N+k; Aeq=[];beq=[]
    for p in parts:
        r=np.zeros(nv); r[p]=1; Aeq.append(r); beq.append(1)
        for d in range(k):
            r=np.zeros(nv); r[p]=A[p,d]; r[N+d]=-1; Aeq.append(r); beq.append(0)
    res=linprog(np.zeros(nv),A_eq=np.array(Aeq),b_eq=beq,bounds=[(0,None)]*N+[(None,None)]*k,method='highs')
    return (res.x[N:],res.x[:N]) if res.status==0 else None
def project(A,lv,t):
    # Qbar(x) ∝ nu_x exp(theta.A_x) with mean t: minimize logZ(theta)-theta.t
    f=lambda th:(lambda L:(L.max()+np.log(np.exp(L-L.max()).sum()))-th@t)(lv+A@th)
    def g(th):
        L=lv+A@th; q=np.exp(L-L.max()); q/=q.sum(); return A.T@q-t
    r=minimize(f,np.zeros(A.shape[1]),jac=g,method='BFGS',options={'gtol':1e-12,'maxiter':10000})
    L=lv+A@r.x; q=np.exp(L-L.max()); return q/q.sum()
def KL(p,q): m=p>0; return float(np.sum(p[m]*np.log(p[m]/q[m])))
worst=9; cnt=0
for trial in range(300):
    k=int(rng.integers(1,3)); N=int(rng.integers(k+2,8 if k==1 else 8)); c=math.ceil(N/(k+1))
    A=rng.normal(size=(N,k))*rng.choice([.5,1,3]); lv=rng.normal(size=N)*rng.choice([0,.5,2])
    for parts in partitions(N,c):
        r=common_point(A,parts,k)
        if r: break
    else: raise SystemExit('no Tverberg partition found?!')
    t,w=r
    # nudge t into interior check: Qbar exists in E iff t interior of conv(A); random data -> generic
    Q=project(A,lv,t)
    assert np.allclose(A.T@Q,t,atol=1e-7)
    vals=[]
    for p in parts:
        P=np.zeros(N); P[p]=w[p]
        Qp=project(A,lv,A.T@P)              # projection of P_j onto E, computed independently
        assert np.allclose(Qp,Q,atol=1e-6)
        assert KL(P,Q) >= -math.log(Q[p].sum())-1e-9
        vals.append(KL(P,Qp))
    gap=max(vals)-math.log(c); worst=min(worst,gap); cnt+=1
    assert gap>-1e-7, (k,N,gap)
print('trials',cnt,'min over trials of [max_j D(P_j||E) - log c] =',worst)
