# For every cyclic char poly f of Sp4(F2): count Omega = nondegenerate alternating forms w on A=F2[T]/f
# with w(tx,ty)=w(x,y) (q odd => q=1 mod 2), compare #Sp*#Omega/#A^x with the actual count of cyclic elements.
import itertools, numpy as np
from collections import Counter
p=2
J=np.array([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])
def rank(A):
    A=A.copy()%p; r=0
    for c in range(A.shape[1]):
        piv=[i for i in range(r,A.shape[0]) if A[i,c]]
        if not piv: continue
        A[[r,piv[0]]]=A[[piv[0],r]]
        for i in range(A.shape[0]):
            if i!=r and A[i,c]: A[i]=(A[i]-A[i,c]*A[r])%p
        r+=1
    return r
def cyclic(M):
    for e in itertools.product(range(p),repeat=4):
        v=np.array(e); vs=[v]
        for _ in range(3): vs.append((M@vs[-1])%p)
        if rank(np.array(vs))==4: return True
    return False
def charpoly(M): return tuple(int(round(c))%p for c in np.poly(M.astype(float)))
cnt=Counter(); G=0
for bits in range(1<<16):
    M=np.array([(bits>>i)&1 for i in range(16)]).reshape(4,4)
    if not ((M.T@J@M-J)%2==0).all(): continue
    G+=1
    if cyclic(M): cnt[charpoly(M)]+=1
alts=[]
for b in itertools.product(range(2),repeat=6):
    W=np.zeros((4,4),int); k=0
    for i in range(4):
        for j in range(i+1,4): W[i,j]=W[j,i]=b[k]; k+=1
    if rank(W)==4: alts.append(W)
for cp,c in sorted(cnt.items()):
    # companion matrix of cp (monic, coefficients high->low)
    a=cp[1:]; C=np.zeros((4,4),int)
    for i in range(1,4): C[i,i-1]=1
    for i in range(4): C[i,3]=(-a[3-i])%p
    Om=sum(1 for W in alts if ((C.T@W@C-W)%p==0).all())
    # units of A = number of vectors v with the matrix poly(C) invertible
    U=0
    for e in itertools.product(range(p),repeat=4):
        P=sum(e[i]*np.linalg.matrix_power(C,i) for i in range(4))%p
        if rank(P)==4: U+=1
    print(cp,"count",c,"Omega",Om,"units",U,"pred",G*Om/U)
