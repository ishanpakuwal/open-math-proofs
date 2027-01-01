import sympy as sp, itertools
x,y=sp.symbols('x y')
def formula(k):
    s_=sum(sp.binomial(k,s)*((s+1)*x**(k-s+1)*(1+y)**s + x**(k-s)*y*(1+y)**s + x**(k-s)*((1+y)**s+s*y*(1+y)**(s-1))) for s in range(k+1))
    return sp.expand(s_)
def conj(n): return sp.expand((x+y+1)**(n-2)*(x**2+y**2+1+(n+1)*(x*y+x+y)))
# brute force
def shuf(k,l):
    A=['a%d'%i for i in range(k)]; B=['b%d'%i for i in range(l)]
    res=set()
    for sa in range(1<<k):
        wa=[A[i] for i in range(k) if sa>>i&1]
        for sb in range(1<<l):
            wb=[B[i] for i in range(l) if sb>>i&1]
            L=len(wa)+len(wb)
            for pos in itertools.combinations(range(L),len(wa)):
                w=[None]*L; ia=iter(wa); ib=iter(wb)
                for p in range(L): w[p]=next(ia) if p in pos else next(ib)
                res.add(tuple(w))
    return res
def issub(u,v):
    it=iter(v); return all(c in it for c in u)
def leq(u,v,k,l):
    # v from u by removing A letters and adding B letters: u|common = v|common ; A(v)⊆A(u), B(u)⊆B(v)
    Au={c for c in u if c[0]=='a'}; Av={c for c in v if c[0]=='a'}
    Bu={c for c in u if c[0]=='b'}; Bv={c for c in v if c[0]=='b'}
    if not (Av<=Au and Bu<=Bv): return False
    common=Av|Bu
    return [c for c in u if c in common]==[c for c in v if c in common]
def G(k,l):
    S=shuf(k,l); tot=0
    rk=lambda w:(k-sum(c[0]=='a' for c in w))+sum(c[0]=='b' for c in w)
    for u in S:
        for v in S:
            if leq(u,v,k,l): tot+=x**rk(u)*y**(k+l-rk(v))
    return sp.expand(tot)
for n in range(1,7):
    k=n-1
    b=G(k,1) if n<=5 else None
    print(n, sp.expand(formula(k)-conj(n))==0 if n>=2 else sp.expand(formula(k)), b is None or sp.expand(b-formula(k))==0)
print(G(2,2))
print("----")
for k in range(0,4):
    for l in range(0,4):
        if k+l<=5:
            g=G(k,l); print(k,l,sp.factor(g))
