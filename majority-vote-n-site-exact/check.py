"""Numerical check of the n-site approximation for the 1D majority-vote model (Tilles-Fontanari 2012).
1. exact master equation on a small ring against the n-site equations (n = 3, 4, 5);
2. simulation on a large ring against the n-site steady state and Eqs. (24), (34), (35)."""
import itertools, math, random
import numpy as np
from scipy.integrate import solve_ivp
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import expm_multiply

def nsite(p, n, t):
    S=list(itertools.product((0,1),repeat=n)); ix={w:i for i,w in enumerate(S)}
    def rhs(_,q):
        f=lambda w:q[ix[w]]
        cl=lambda x: f(x[:-1])*f(x[1:])/(f(x[1:-1]+(0,))+f(x[1:-1]+(1,)))
        out=np.zeros(len(S))
        for w,i in ix.items():
            fl=lambda k: w[:k]+(1-w[k],)+w[k+1:]
            r = cl((w[1],)+fl(0)) if w[0]==w[1] else -cl((w[1],)+w)
            r+= cl(fl(n-1)+(w[-2],)) if w[-1]==w[-2] else -cl(w+(w[-2],))
            for k in range(1,n-1):
                if w[k-1]==w[k+1]: r+= f(fl(k)) if w[k]==w[k-1] else -f(w)
            out[i]=r
        return out
    q0=[math.prod(p if b else 1-p for b in w) for w in S]
    s=solve_ivp(rhs,(0,t),q0,rtol=1e-10,atol=1e-12)
    return dict(zip(S,s.y[:,-1]))

def ring(p,L,t):
    N=1<<L; s=np.arange(N); bit=lambda k:(s>>(k%L))&1
    P=np.ones(N)
    for k in range(L): P*=np.where(bit(k),p,1-p)
    r=[];c=[];v=[]
    for k in range(L):
        a=s[(bit(k-1)==bit(k+1))&(bit(k)!=bit(k-1))]
        r+=[a^(1<<k),a]; c+=[a,a]; v+=[np.ones(len(a)),-np.ones(len(a))]
    A=coo_matrix((np.concatenate(v),(np.concatenate(r),np.concatenate(c))),shape=(N,N)).tocsr()
    P=expm_multiply(A*t,P)
    def pr(w):
        m=np.ones(N,bool)
        for k,b in enumerate(w): m&=bit(k)==b
        return P[m].sum()
    return pr

p=.3
for t in (.5,2.0):
    pr=ring(p,16,t)
    for n in (3,4,5):
        q=nsite(p,n,t)
        print(f"t={t} n={n} ring of 16, largest difference over all {2**n} strings: {max(abs(q[w]-pr(w)) for w in q):.1e}")
q3=nsite(p,3,2.0); w=(1,1,1,1)
print("3-site estimate of p(1111)", q3[(1,1,1)]**2/(q3[(1,1,1)]+q3[(1,1,0)]), "exact", ring(p,16,2.0)(w))

rng=np.random.default_rng(7)
for p in (.3,.6):
    L=2_000_000
    s=(rng.random(L)<p).astype(np.int8)
    act=np.flatnonzero((np.roll(s,1)==np.roll(s,-1))&(s!=np.roll(s,1)))
    rng.shuffle(act); s=s.tolist()
    for i in act.tolist():
        if s[i-1]==s[(i+1)%L]!=s[i]: s[i]=s[i-1]
    s=np.array(s)
    for n in (3,4,5):
        q=nsite(p,n,30.); code=sum(np.roll(s,-k).astype(int)<<(n-1-k) for k in range(n))
        h=np.bincount(code,minlength=2**n)/L
        print(f"p={p} n={n} simulation, largest difference: {max(abs(q[w]-h[int(''.join(map(str,w)),2)]) for w in q):.1e}")
    r=math.sqrt(p*(1-p)); y=r*r*math.cosh(2*r)-r/2*math.sinh(2*r); R=p*p*(3-2*p); q=nsite(p,3,30.)
    print("  formulas",R,R-y,R-2*y," 3-site equations",sum(v for w,v in q.items() if w[0]),q[(1,1,0)]+q[(1,1,1)],q[(1,1,1)])
