import numpy as np, sys
def cycles(n,k):
    r=n%k; s=(n%(k+1)-1)%(k+1)
    L=lambda j: (j-r)%k if j<k else k
    R=lambda j: (j-s)%(k+1)
    par=list(range(k+1))
    def f(x):
        while par[x]!=x: x=par[x]
        return x
    for j in range(k+1):
        a,b=f(L(j)),f(R(j)); par[a]=b
    comp={}
    for x in range(k+1): comp.setdefault(f(x),[]).append(x)
    return [sorted(c) for c in comp.values() if k not in c],r,s
def vec(n,k,C,r):
    b=[1 if i in C else 0 for i in range(k)]
    a=[-b[(j-r)%k] for j in range(k)]
    G=[0]*(n+2*k+1)
    for j in range(k): G[j+1]+=a[j]; G[n+k+1+j]+=b[j]
    Phi=np.polydiv(np.array([1]+[0]*(k-1)+[-1]),np.array([1,-1]))  # dummy
    # Phi coefficients low->high
    P=np.convolve(np.ones(k,dtype=np.int64),np.r_[1,np.zeros(k,dtype=np.int64),-1].astype(np.int64))
    # (1+..+z^{k-1})(1-z^{k+1}) = Phi ; P[0]=1
    q=[0]*(n+1); G=list(G)
    for i in range(len(G)):
        if i<=n:
            c=G[i]; q[i]=c
            for t,p in enumerate(P):
                if i+t<len(G): G[i+t]-=c*p
    assert all(x==0 for x in G),(n,k)
    assert q[0]==0
    return np.array(q[1:],dtype=np.int64)
def gram(n,k):
    cs,r,s=cycles(n,k)
    V=[vec(n,k,C,r) for C in cs]
    S=np.sign(np.subtract.outer(np.arange(n),np.arange(n))).T
    # check kernel
    A=np.where((np.subtract.outer(np.arange(n),np.arange(n)).T>0)&(np.subtract.outer(np.arange(n),np.arange(n)).T<=k),1,0); A=A-A.T
    for v in V: assert not (A@v).any()
    return cs,r,s,np.array([[V[i]@S@V[j] for j in range(len(V))] for i in range(len(V))])
if __name__=="__main__":
  for n in range(6,int(sys.argv[1]),2):
    for k in range(1,n-1):
      cs,r,s,G=gram(n,k)
      if len(cs)>=int(sys.argv[2]):
        print(n,k,r,s,[len(c) for c in cs],[c[0] for c in cs],'row0',G[0].tolist(),round(np.linalg.det(G)))
