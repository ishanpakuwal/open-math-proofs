import itertools, numpy as np
from fractions import Fraction as F
q=2
def mats(n):
    for bits in itertools.product(range(q),repeat=n*n): yield np.array(bits).reshape(n,n)
def rank2(M):
    M=M.copy()%2; r=0; rows,cols=M.shape
    for c in range(cols):
        p=[i for i in range(r,rows) if M[i,c]]
        if not p: continue
        M[[r,p[0]]]=M[[p[0],r]]
        for i in range(rows):
            if i!=r and M[i,c]: M[i]^=M[r]
        r+=1
    return r
def cyclic(A,n):
    # exists v with v,Av,...,A^{n-1}v independent
    for v in itertools.product(range(q),repeat=n):
        v=np.array(v)
        if not v.any(): continue
        K=[v]; 
        for _ in range(n-1): K.append(A.dot(K[-1])%2)
        if rank2(np.array(K))==n: return True
    return False
for n in (3,4):
  for r in range(1,n):
    tot=cyc=0
    for A in mats(n):
        # stabilizer of span(e_1..e_r): A maps it into itself: A[i,j]=0 for i>=r, j<r ; invertible
        if any(A[i,j] for i in range(r,n) for j in range(r)): continue
        if rank2(A)<n: continue
        tot+=1; cyc+=cyclic(A,n)
    print(n,r,cyc,tot,F(cyc,tot))
