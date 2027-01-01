import itertools, sympy as sp
x,y=sp.symbols('x y')
def lean_G(k):
    words=[]
    for r in range(k+1):
        for S in itertools.combinations(range(k),r):
            S=frozenset(S); words.append((S,None))
            s=sorted(S)
            for p in range(len(s)+1): words.append((S,frozenset(s[:p])))  # downsets = prefixes
    def le(u,v):
        (S,D),(T,E)=u,v
        if not T<=S: return False
        if D is not None and E is None: return False
        if D is not None and E is not None and E!=T&D: return False
        return True
    rk=lambda u:(k-len(u[0]))+(1 if u[1] is not None else 0)
    return sp.expand(sum(x**rk(u)*y**(k+1-rk(v)) for u in words for v in words if le(u,v)))
def real_G(k):
    letters=[('a',i) for i in range(k)]+[('b',0)]
    W=set()
    for r in range(k+2):
        for sub in itertools.combinations(letters,r):
            A=[c for c in sub if c[0]=='a']; B=[c for c in sub if c[0]=='b']
            for pos in itertools.combinations(range(r),len(B)):
                w=[];ai=iter(A);bi=iter(B)
                for p in range(r): w.append(next(bi) if p in pos else next(ai))
                W.add(tuple(w))
    def le(u,v):
        ua=[c for c in u if c[0]=='a']; va=[c for c in v if c[0]=='a']
        ub=[c for c in u if c[0]=='b']; vb=[c for c in v if c[0]=='b']
        if not set(va)<=set(ua) or not set(ub)<=set(vb): return False
        common=set(u)&set(v)
        return [c for c in u if c in common]==[c for c in v if c in common]
    rk=lambda u: (k-sum(1 for c in u if c[0]=='a'))+sum(1 for c in u if c[0]=='b')
    return sp.expand(sum(x**rk(u)*y**(k+1-rk(v)) for u in W for v in W if le(u,v)))
for k in range(0,5): print(k, sp.expand(lean_G(k)-real_G(k))==0)
