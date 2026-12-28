"""Exact checks for the minimal-kinematics amplitude formula (Cachazo-Early, arXiv:2003.07958).
1. amplitude and reduced determinant from the definitions (rational arithmetic) against (2.4) and (5.1);
2. k=2: the sum over planar cubic diagrams against (2.4), which fixes the overall sign;
3. uniqueness of the solution for small k, n by Groebner basis."""
import random, itertools, sympy as sp
from sympy import Rational as Q
random.seed(5)
def setup(k,N):
    x=random.sample(range(-30,31),N); X=lambda i:x[i%N]
    kin=[]
    for i in range(N):
        kin.append((X(i)-X(i+k-1),[(i+r)%N for r in range(k)]))
        kin.append((X(i+k-1)-X(i-1),[(i+r)%N for r in range(k-1)]+[N]))
    return x,X,kin
def C(X,N,l):
    p=1
    for i in range(N):
        a,b=sorted((i,(i+l)%N)); p*=X(a)-X(b)
    return Q(p)
def test(k,N):
    x,X,kin=setup(k,N)
    z={(b,i):sp.Symbol(f'z{b}_{i}') for b in range(N) for i in range(1,k)}
    row=lambda p,num: ([1]+[Q(X(p))**i if num else z[p,i] for i in range(1,k)]) if p<N else [0]*(k-1)+[1]
    val={z[b,i]:Q(X(b))**i for b,i in z}
    minor=lambda c: sp.Matrix([row(p,True) for p in c]).det()
    A=random.sample(range(N),k)
    keep=[(b,i) for b in range(N) if b not in A for i in range(1,k)]
    grad={v:0 for v in z}; H=sp.zeros(len(keep))
    for s,c in kin:                      # symbolic derivatives of s*log(minor), evaluated at the solution
        P=sp.Matrix([row(p,False) for p in c]).det(method='berkowitz'); D=P.subs(val)
        d={v:sp.diff(P,z[v]) for v in z if v[0] in c}; dv={v:d[v].subs(val) for v in d}
        for v in d: grad[v]+=s*dv[v]/D
        for a,u in enumerate(keep):
            for b,w in enumerate(keep):
                if u in d and w in d: H[a,b]+=s*(sp.diff(d[u],z[w]).subs(val)/D-dv[u]*dv[w]/D**2)
    assert all(g==0 for g in grad.values())
    lst=A+[N]; V=1
    for i in range(k+1): V*=minor(lst[:i]+lst[i+1:])
    red=H.det()/V**2
    n=N+1; PT=1
    for t in range(n): PT/=minor([(t+r)%n for r in range(k)])
    R=1
    for t in range(N-k+1,N): R*=minor([(t+r)%N for r in range(k)])
    for t in range(N-k+1,N+1): R/=minor([(t+r)%n for r in range(k)])
    sg=(-1)**((k-1)*(n-k-1))
    d51=sg/sp.prod([C(X,N,l)**(2*k-1-2*l) for l in range(1,k)])
    m24=sg*R**2/sp.prod([C(X,N,l) for l in range(1,k)])
    return red==d51, PT**2/red==m24
def diagrams(n,s):                       # sum over planar cubic trees, propagators 1/s_{i..j}
    from functools import lru_cache
    @lru_cache(None)
    def b(i,j):                          # current of legs i..j, all propagators included
        if i==j: return Q(1)
        t=sum(b(i,l)*b(l+1,j) for l in range(i,j))
        return t if j-i+1==n-1 else t/s(i,j)
    return b(1,n-1)
print('k n  (5.1)  (2.4)')
for k,N in [(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]:
    print(k,N+1,*test(k,N))
print('k=2, sum over planar cubic diagrams = R^2/C (no extra sign):')
for N in (3,4,5,6):
    x,X,kin=setup(2,N); n=N+1; S={}
    for s,c in kin: S[frozenset(c)]=S.get(frozenset(c),0)+s
    # legs 1..n-1 are labels 0..N-1, leg n is label N
    mand=lambda i,j: Q(sum(S.get(frozenset(p),0) for p in itertools.combinations(range(i-1,j),2)))
    val=diagrams(n,mand)
    print(n, val==(Q(X(N-1))-X(0))**2/C(X,N,1))     # R_n^(2) = |n-1,1| up to sign
print('uniqueness by Groebner basis (first k points and the last fixed):')
for k,N in [(2,4),(2,5),(3,5)]:
    x,X,kin=setup(k,N)
    un={(b,i):sp.Symbol(f'z{b}_{i}') for b in range(k,N) for i in range(1,k)}
    row=lambda p,g: ([1]+[g[p,i] for i in range(1,k)]) if p<N else [0]*(k-1)+[1]
    G={(b,i):sp.Symbol(f'y{b}_{i}') for b in range(N) for i in range(1,k)}
    sub={G[b,i]:(Q(X(b))**i if b<k else un[b,i]) for b,i in G}
    num={v:0 for v in G}; prod=1
    for s,c in kin:
        P=sp.Matrix([row(p,G) for p in c]).det(); D=sp.expand(P.subs(sub)); prod*=D
        for v in G: num[v]+=s*sp.diff(P,G[v]).subs(sub)/D
    eq=[sp.numer(sp.together(e)) for e in num.values() if e!=0]; eq=[e for e in eq if e!=0]
    w=sp.Symbol('w'); vs=list(un.values())
    # saturate: remove the locus where a minor vanishes
    fac=[f for f,_ in sp.factor_list(prod)[1]]
    gb=sp.groebner(eq+[w*sp.prod(fac)-1],w,*vs,order='grevlex')
    ok=all(gb.contains(un[b,i]-Q(X(b))**i) for b,i in un)
    print(k,N+1,ok)
