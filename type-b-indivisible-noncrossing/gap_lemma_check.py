"""Checks the two combinatorial lemmas of the write-up on all of NC^B(N), N <= 6:
 (I)  for every w in [e,c] and every position a: delta_w(a) + delta_K(K^-1(a)) = 1, K = w^-1 c;
 (G)  for k | N: (w and K both 1 mod k)  <=>  every gap of w satisfies gap + delta == 1 (mod k).
Positions: i -> i-1, -i -> N+i-1 on Z/2N; c is the rotation by one step."""
import itertools,sys
sys.path.insert(0,__file__.rsplit('/',1)[0])
from check import mul, inv, simple, reflen, one_mod_k
def pos(x,N): return x-1 if x>0 else N-x-1
def perm2N(w):
    N=len(w); P=[0]*(2*N)
    for i in range(1,N+1):
        P[pos(i,N)]=pos(w[i-1],N); P[pos(-i,N)]=pos(-w[i-1],N)
    return P
def gap(P,a,M): return (P[a]-a)%M or M
def delta(P,a,M): return 1 if gap(P,a,M)>M//2 else 0
for N in range(1,7):
    e=tuple(range(1,N+1)); c=e
    for i in range(N): c=mul(c,simple(N,i))
    L=reflen(c); M=2*N; ncb=[]
    for p in itertools.permutations(range(1,N+1)):
        for sg in itertools.product((1,-1),repeat=N):
            w=tuple(a*b for a,b in zip(p,sg)); K=mul(inv(w),c)
            if reflen(w)+reflen(K)==L: ncb.append((w,K))
    badI=0; res=[]
    for w,K in ncb:
        P,Q=perm2N(w),perm2N(K); Qi=[0]*M
        for i,x in enumerate(Q): Qi[x]=i
        badI+=sum(1 for a in range(M) if delta(P,a,M)+delta(Q,Qi[a],M)!=1)
    for k in range(2,N+1):
        if N%k==0:
            mism=0
            for w,K in ncb:
                P=perm2N(w)
                gc=all((gap(P,a,M)+delta(P,a,M))%k==1%k for a in range(M))
                mism+= (one_mod_k(w,k) and one_mod_k(K,k))!=gc
            res.append((k,mism))
    print(f"N={N}: |NC^B|={len(ncb)}, identity (I) failures {badI}, lemma (G) mismatches by k {res}")
