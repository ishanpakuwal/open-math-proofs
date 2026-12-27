# Brute force from the paper's Definitions 2-4 for S = {a,...,m}:
# checks the closed forms of the outcome o and optimal action opt, the convergence
# point xi, tr^m_a = ceil((m-1)/(m-a)), and both parts of Conjecture 16.
from math import isqrt
def run(a,m,N):
    o=[0]*(N+1); opt=[None]*(N+1)
    for x in range(a,N+1):
        best=None
        for s in range(a,m+1):
            if s<=x:
                v=s-o[x-s]
                if best is None or v>=best: best,bs=v,s
        o[x]=best; opt[x]=bs
    return o,opt
bad=0
for m in range(2,41):
    tr=[]
    for a in range(1,m):
        d=m-a; z=lambda j: m if j<0 else max(0,a-j*d)
        R=a//d+4; N=2*m*R
        o,opt=run(a,m,N)
        for x in range(N+1):
            j,r=divmod(x,2*m); zj=z(j)
            f=0 if r<zj else r if r<=m else m if r<m+zj else 2*m-r
            bad+= o[x]!=f
            if x>=a:
                g=r+m-z(j-1) if max(zj,1)<=r<z(j-1) else m
                bad+= opt[x]!=g
        xi=max(x for x in range(a,N+1) if opt[x]!=m)+1
        J=[j for j in range(1,R+2) if 2*(j-1)*m<=xi<=2*j*m]
        bad+= J!=[-(-(m-1)//d)]
        tr.append(J[0])
    xs=sorted(set(tr)); K=len(xs)
    bad+= K!=isqrt(4*m-7)
    M=[tr.count(v) for v in xs]
    bad+= any(M[K-1-i]!=xs[i+1]-xs[i] for i in range(K-1))
print("m = 2..40: mismatches", bad)
