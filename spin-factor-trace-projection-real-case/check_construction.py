import numpy as np, itertools, sys
P={'I':np.eye(2),'X':np.array([[0,1],[1,0]]),'Z':np.array([[1,0],[0,-1]]),'Y':np.array([[0,-1j],[1j,0]])}
def mat(s):
    M=np.array([[1.0]])
    for c in s: M=np.kron(M,P[c])
    return M
def anti(a,b): # pauli strings anticommute iff odd number of positions with different non-I letters
    return sum(1 for x,y in zip(a,b) if x!='I' and y!='I' and x!=y)%2==1
def find(n,k):
    cands=[s for s in map(''.join,itertools.product('IXYZ',repeat=n)) if s.count('Y')%2==0 and s!='I'*n]
    def rec(ch,start):
        if len(ch)==k: return ch
        for i in range(start,len(cands)):
            if all(anti(cands[i],c) for c in ch):
                r=rec(ch+[cands[i]],i+1)
                if r: return r
        return None
    return rec([],0)
for n in [1,2,3,4,5]:
    S=find(n,2*n)
    if S is None: print(n,'no real symmetric anticommuting 2n-set of dim 2^n'); continue
    M=[np.real(mat(s)) for s in S]
    # proof construction: diagonalise last
    w,U=np.linalg.eigh(M[-1]); U=U[:,np.argsort(-w)]; h=2**(n-1)
    Ms=[U.T@m@U for m in M]
    y=np.random.randn(h); y/=np.linalg.norm(y)
    L=[m[:h,h:] for m in Ms[:-1]]
    B=np.array([l@y for l in L]).T  # columns L_j y
    if B.shape[1]>=h: print(n,S,'2n-1 >= 2^(n-1): construction impossible'); continue
    Q,_=np.linalg.qr(np.hstack([B,np.random.randn(h,1)]))
    x=Q[:,-1]
    v=U@np.concatenate([x,y])/np.sqrt(2)
    print(n,S,'max |v^T s_j v| =',max(abs(v@m@v) for m in M),'|v|=',np.linalg.norm(v))
