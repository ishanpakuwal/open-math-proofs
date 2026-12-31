from collections import deque
S=[((-1,1,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)),
   ((1,0,0,0),(2,-1,1,0),(0,0,1,0),(0,0,0,1)),
   ((1,0,0,0),(0,1,0,0),(0,1,-1,2),(0,0,0,1)),
   ((1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,1,-1))]
I4=tuple(tuple(1 if i==j else 0 for j in range(4)) for i in range(4))
def mul(a,b): return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(4)) for j in range(4)) for i in range(4))
def wmat(w):
    m=I4
    for i in w: m=mul(m,S[i])
    return m
P=tuple(tuple(1 if i+j==3 else 0 for j in range(4)) for i in range(4))
FL=[3,2,1,0]
LMAX=12
# BFS ball, nf by prepending
nfs=[[]]; idx={I4:0}; lev=[0]
frontier=[0]
for L in range(1,LMAX+1):
    nxt=[]
    for k in frontier:
        for i in range(4):
            m=mul(S[i],wmat(nfs[k]))
            if m not in idx:
                idx[m]=len(nfs); nfs.append([i]+nfs[k]); lev.append(L); nxt.append(idx[m])
    frontier=nxt
N=len(nfs); mats=[wmat(w) for w in nfs]
N11=sum(1 for l in lev if l<=11)
assert all(lev[k]<=lev[k+1] for k in range(N-1))
succ=[[idx[mul(S[i],mats[k])] for k in range(N11)] for i in range(4)]
def inv(k): return wmat(nfs[k][::-1])
def minors_zero(q):
    d=[[q[i][j]-(1 if i==j else 0) for j in range(4)] for i in range(4)]
    return all(d[a][c]*d[b][e]-d[a][e]*d[b][c]==0 for a in range(4) for b in range(4) for c in range(4) for e in range(4))
def upclosure(start,Lmax):
    S_={start}; q=[start]
    while q:
        k=q.pop(); iv=inv(k)
        for k2 in range(N):
            if lev[k]<lev[k2]<=Lmax and k2 not in S_ and minors_zero(mul(iv,mats[k2])):
                S_.add(k2); q.append(k2)
    return sorted(S_)
def twinv(m): return mul(mul(mul(P,m),P),m)==I4
if __name__=="__main__":
    print(N,N11)
    u=idx[wmat([0,1,0,1,2,3,2,3])]; v=idx[wmat([1,0,1,2,3,2,1,0,1,2,3,2])]
    print('u',u,lev[u],'v',v,lev[v])
    U=upclosure(u,10); print('U',len(U))
    C=[k for k in U if lev[k]==10 and twinv(mats[k])]; print('cands',C,[nfs[k] for k in C])
    for k in C:
        Uk=upclosure(k,12); print(k,len(Uk), v in Uk)
