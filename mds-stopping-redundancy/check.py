# Sanity checks for the supports argument on Reed-Solomon (MDS) codes over prime fields.
import itertools, sys
from math import comb

def rs_dual_supports(n,k,q):
    # C = RS [n,k] over F_q (q prime), evaluation points 0..n-1 (n<=q) ; dual is GRS [n,n-k].
    # Parity-check H rows: dual codewords. Compute C generator, then dual by brute force basis.
    pts=list(range(n))
    G=[[pow(a,i,q) for a in pts] for i in range(k)]
    # dual basis: solve G x = 0 by Gaussian elimination
    M=[r[:] for r in G]; piv=[]; r=0
    for c in range(n):
        p=next((i for i in range(r,k) if M[i][c]%q),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; inv=pow(M[r][c],q-2,q)
        M[r]=[x*inv%q for x in M[r]]
        for i in range(k):
            if i!=r and M[i][c]:
                f=M[i][c]; M[i]=[(a-f*b)%q for a,b in zip(M[i],M[r])]
        piv.append(c); r+=1
    free=[c for c in range(n) if c not in piv]
    B=[]
    for f in free:
        v=[0]*n; v[f]=1
        for i,c in enumerate(piv): v[c]=(-M[i][f])%q
        B.append(v)
    cnt={}
    for coef in itertools.product(range(q),repeat=len(B)):
        v=[sum(c*b[j] for c,b in zip(coef,B))%q for j in range(n)]
        s=frozenset(j for j in range(n) if v[j])
        if s: cnt[s]=cnt.get(s,0)+1
    return cnt

def e(w,k,q):
    m=w-k
    return sum((-1)**j*comb(w,j)*(q**(m-j)-1) for j in range(m))

def sigma(n,k,sizes):
    from pysat.examples.rc2 import RC2
    from pysat.formula import WCNF
    sets=[frozenset(c) for s in sizes for c in itertools.combinations(range(n),s)]
    w=WCNF()
    for t in range(1,n-k+1):
        for T in itertools.combinations(range(n),t):
            T=set(T)
            w.append([i+1 for i,A in enumerate(sets) if len(A&T)==1])
    for i in range(len(sets)): w.append([-(i+1)],weight=1)
    with RC2(w) as r:
        m=r.compute(); return sum(1 for v in m if v>0)

for (n,k,qs) in [(6,2,[7,11]),(7,2,[7,11]),(7,1,[7,11])]:
    for q in qs:
        cnt=rs_dual_supports(n,k,q)
        ok=all(cnt.get(frozenset(W),0)==e(len(W),k,q) for w in range(1,n+1) for W in itertools.combinations(range(n),w))
        print(f'[{n},{k}] over F_{q}: support counts match e_q formula for all W: {ok}; sizes present', sorted({len(s) for s in cnt}))
    print(f'  sigma({n},{k}) with all sizes >= k+1 =', sigma(n,k,range(k+1,n+1)),
          '; with only size k+1 (single-exclusion) =', sigma(n,k,[k+1]))
