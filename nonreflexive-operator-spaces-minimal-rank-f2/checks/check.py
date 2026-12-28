import itertools
import numpy as np
A=[np.array(a) for a in ([[1,1,1,1],[1,1,1,0],[1,1,0,0],[1,0,0,1]],[[1,1,1,0],[1,1,0,1],[1,0,1,1],[0,0,0,1]],[[1,1,0,1],[1,0,0,1],[0,0,1,0],[0,0,1,1]])]
B=np.array([[0,0,1,1],[0,0,0,0],[0,0,0,0],[1,0,1,1]])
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
S=[]
for c in itertools.product((0,1),repeat=3):
    M=sum(ci*a for ci,a in zip(c,A))%2 if any(c) else np.zeros((4,4),int)
    S.append(M)
    if any(c): print(c,'rank',rank2(M))
print('B in S?', any((B%2==M).all() for M in S))
ok=True
for x in itertools.product((0,1),repeat=4):
    x=np.array(x); bx=B@x%2
    if not any(((M@x)%2==bx).all() for M in S): ok=False; print('fail at',x)
print('B x in S x for all x:',ok)
print('rank B',rank2(B))
# structure: for each coset element B+s, kernel
for c in itertools.product((0,1),repeat=3):
    M=(B+sum(ci*a for ci,a in zip(c,A)))%2
    ker=[x for x in itertools.product((0,1),repeat=4) if any(x) and not ((M@np.array(x))%2).any()]
    print(c,'rank',rank2(M),'kernel size',len(ker))
