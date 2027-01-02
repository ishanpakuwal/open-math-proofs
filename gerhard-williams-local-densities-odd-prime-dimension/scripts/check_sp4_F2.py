import itertools, numpy as np
J=np.array([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])
def cyclic(M):
    v=None
    for e in itertools.product([0,1],repeat=4):
        e=np.array(e); vs=[e]
        for _ in range(3): vs.append(M.dot(vs[-1])%2)
        if rank2(np.array(vs))==4: return True
    return False
def rank2(A):
    A=A.copy()%2; r=0
    for c in range(A.shape[1]):
        p=[i for i in range(r,A.shape[0]) if A[i,c]]
        if not p: continue
        A[[r,p[0]]]=A[[p[0],r]]
        for i in range(A.shape[0]):
            if i!=r and A[i,c]: A[i]^=A[r]
        r+=1
    return r
def charpoly(M):
    # over F2: coefficients via numpy poly on integers then mod 2
    c=np.round(np.poly(M)).astype(int)%2
    return tuple(c)
target=tuple(np.array([1,0,1,0,1])%2)  # (T^2+T+1)^2 = T^4+T^2+1
cnt=0;n=0;tot=0
for bits in range(1<<16):
    M=np.array([(bits>>i)&1 for i in range(16)]).reshape(4,4)
    if not ((M.T.dot(J).dot(M)-J)%2==0).all(): continue
    tot+=1
    if charpoly(M)==target:
        n+=1
        if cyclic(M): cnt+=1
print("Sp4(2) size",tot,"charpoly (T^2+T+1)^2:",n,"cyclic:",cnt,"predicted 120")
