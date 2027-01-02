import mpmath as mp, itertools, numpy as np
mp.mp.dps=30
X=list(itertools.product([0,1],repeat=3))
P=[((0,),(0,)),((1,),(1,2)),((2,),(0,1,2)),((0,1),(0,1)),((0,2),(0,2)),((1,2),(1,2)),((0,1,2),(0,1,2))]
def ells(q,M):
    out=[]
    for x in X:
        out.append(sum(q[k] for k,z in enumerate(X) if all(z[v]==x[v] for v in M)))
    return out
def F(q7):
    q=list(q7)+[mp.mpf(1)]
    r=[]
    for L,M in P:
        e=ells(q,M)
        r.append(sum((-1)**sum(x[v] for v in L)*mp.log(e[k]) for k,x in enumerate(X))/8)
    return mp.matrix(r)
def J(q7):
    q=list(q7)+[mp.mpf(1)]
    Jm=mp.matrix(7,7)
    for i,(L,M) in enumerate(P):
        e=ells(q,M)
        for j in range(7):
            Jm[i,j]=sum((-1)**sum(x[v] for v in L)*(1 if all(X[j][v]==x[v] for v in M) else 0)/e[k] for k,x in enumerate(X))/8
    return Jm
a=[mp.mpf(x) for x in [1,3,3,1,2,3,2,1][:7]]
b=[mp.mpf(1)/20,5,1,mp.mpf(1)/20,mp.mpf(1)/10,mp.mpf(1)/2,10]
seg=lambda t:[(1-t)*x+t*y for x,y in zip(a,b)]
t0=mp.findroot(lambda t: mp.det(J(seg(t))), 0.5) if False else None
# bisection for root
lo,hi=mp.mpf(0),mp.mpf(1)
for _ in range(100):
    m=(lo+hi)/2
    if mp.det(J(seg(m)))>0: lo=m
    else: hi=m
t0=lo; q0=seg(t0); print('t0',t0)
Jm=J(q0)
U,S,V=mp.svd_r(Jm)
k=V[6,:].T  # kernel direction
print('smallest sv',S[6])
# fold: try q2 = q0 + s k (one side), solve F(q1)=F(q2) with q1 near q0 - s k
for s in [mp.mpf('0.02'),mp.mpf('0.05'),mp.mpf('0.1')]:
    q2=[q0[i]+s*k[i] for i in range(7)]
    target=F(q2)
    try:
        q1=mp.findroot(lambda *z: F(list(z))-target, [q0[i]-s*k[i] for i in range(7)])
        q1=[q1[i] for i in range(7)]
        d=max(abs(q1[i]-q2[i]) for i in range(7))
        print(s,'dist',mp.nstr(d,5),'q1',[mp.nstr(x,8) for x in q1],'q2',[mp.nstr(x,8) for x in q2],'dets',mp.nstr(mp.det(J(q1)),5),mp.nstr(mp.det(J(q2)),5), 'minq', mp.nstr(min(q1+q2),5))
    except Exception as e: print(s,'fail',e)
