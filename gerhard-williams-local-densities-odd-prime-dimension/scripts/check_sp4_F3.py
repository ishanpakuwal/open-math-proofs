import itertools, numpy as np
from collections import Counter
p=3
J=np.array([[0,0,1,0],[0,0,0,1],[p-1,0,0,0],[0,p-1,0,0]])
def key(M): return M.tobytes()
gens=[np.array([[1,0,1,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]]),
      np.array([[1,0,0,0],[0,1,0,0],[1,0,1,0],[0,0,0,1]]),
      np.array([[1,0,0,0],[0,1,0,1],[0,0,1,0],[0,0,0,1]]),
      np.array([[1,1,0,0],[0,1,0,0],[0,0,1,0],[0,0,p-1,1]]),
      np.array([[0,1,0,0],[1,0,0,0],[0,0,0,1],[0,0,1,0]])]
for g in gens: assert ((g.T@J@g-J)%p==0).all()
I=np.eye(4,dtype=np.int64); seen={key(I):I}; fr=[I]
while fr:
    nf=[]
    for M in fr:
        for g in gens:
            N=(M@g)%p; k=key(N)
            if k not in seen: seen[k]=N; nf.append(N)
    fr=nf
G=list(seen.values()); print("order",len(G))
def charpoly(M):
    # Faddeev-LeVerrier mod p needs division; use integer np.poly rounding (entries small)
    return tuple(int(round(c))%p for c in np.poly(M.astype(float)))
def is_cyclic(M):
    for e in itertools.product(range(p),repeat=4):
        v=np.array(e); vs=[v]
        for _ in range(3): vs.append((M@vs[-1])%p)
        A=np.array(vs)%p
        if round(np.linalg.det(A.astype(float)))%p!=0: return True
    return False
cnt=Counter()
for M in G:
    cp=charpoly(M)
    if is_cyclic(M): cnt[cp]+=1
# formula: A=F_p[T]/f, iota: T->T^{-1}; count units of A and units fixed by iota
import sympy as sp
T=sp.symbols('T')
def units_and_fixed(cp):
    f=sp.Poly(list(cp),T,modulus=p)
    n=4; elems=list(itertools.product(range(p),repeat=n))
    def tolist(P):
        c=P.all_coeffs()[::-1]; c=[int(x)%p for x in c]; return tuple(c+[0]*(n-len(c)))
    Tinv=sp.Poly(sp.invert(sp.Poly(T,T,modulus=p).as_expr(),f.as_expr(),T,modulus=p) if False else 0,T,modulus=p)
    # compute T^{-1} mod f: T*(T^3+a T^2+bT+c)+d... use gcdex
    s,t,h=sp.gcdex(sp.Poly(T,T,modulus=p),f)
    Tinv=s  # s*T + t*f = 1
    U=0;Fx=0
    for e in elems:
        a=sp.Poly(list(e[::-1]),T,modulus=p)
        if sp.gcd(a,f).degree()!=0: continue
        U+=1
        ai=sp.Poly(a.as_expr().subs(T,Tinv.as_expr()),T,modulus=p).rem(f)
        if tolist(ai)==tolist(a.rem(f)): Fx+=1
    return U,Fx
for cp,c in sorted(cnt.items()):
    U,Fx=units_and_fixed(cp)
    pred=len(G)*Fx/U
    print(cp,"cyclic count",c,"predicted",pred, "OK" if abs(pred-c)<1e-9 else "MISMATCH")
