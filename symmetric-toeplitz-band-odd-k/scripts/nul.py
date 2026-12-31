import sys
P=2**61-1
def rank(M):
    M=[r[:] for r in M]; n=len(M); m=len(M[0]) if M else 0; r=0
    for c in range(m):
        piv=None
        for i in range(r,n):
            if M[i][c]%P: piv=i;break
        if piv is None: continue
        M[r],M[piv]=M[piv],M[r]
        inv=pow(M[r][c],P-2,P)
        M[r]=[x*inv%P for x in M[r]]
        for i in range(n):
            if i!=r and M[i][c]%P:
                f=M[i][c]; M[i]=[(a-f*b)%P for a,b in zip(M[i],M[r])]
        r+=1
    return r
def S(n,k): return [[1 if 0<abs(i-j)<=k else 0 for j in range(n)] for i in range(n)]
def A(n,k): return [[(1 if 0<j-i<=k else (-1 if 0<i-j<=k else 0)) for j in range(n)] for i in range(n)]
def kerbasis(M):
    # return nullspace basis mod P
    n=len(M); m=len(M[0]); M=[r[:] for r in M]; r=0; pivs=[]
    for c in range(m):
        piv=None
        for i in range(r,n):
            if M[i][c]%P: piv=i;break
        if piv is None: continue
        M[r],M[piv]=M[piv],M[r]; inv=pow(M[r][c],P-2,P); M[r]=[x*inv%P for x in M[r]]
        for i in range(n):
            if i!=r and M[i][c]%P:
                f=M[i][c]; M[i]=[(a-f*b)%P for a,b in zip(M[i],M[r])]
        pivs.append(c); r+=1
    free=[c for c in range(m) if c not in pivs]; B=[]
    for f in free:
        v=[0]*m; v[f]=1
        for i,c in enumerate(pivs): v[c]=(-M[i][f])%P
        B.append(v)
    return B
