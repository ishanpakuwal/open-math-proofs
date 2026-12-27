"""Survey of non-ribbon skew shapes lam/nu in an R x C box with |lam/nu|<=NMAX.
Fibre sizes f(J)=#{T: cDes(T)=J} are found as a nonnegative integer solution (MILP) of
N(D)=f(D)+f(D+{n}), f rotation-invariant, f(empty)=f([n])=0; they are unique (Adin-Reiner-Roichman).
The cyclic descent map is unique iff no descent class D has f(D)>0 and f(D+{n})>0.
Prints counts of (unique, [two descent values or rectangle]) and the shapes where these disagree."""
import itertools, sys
from fractions import Fraction
from collections import Counter
import numpy as np
def partitions_in_box(r,c):
    def rec(i,mx):
        if i==r: yield (); return
        for k in range(mx,-1,-1):
            for rest in rec(i+1,k): yield (k,)+rest
    yield from rec(0,c)
def des_sets(lam,nu):
    res=Counter()
    start=tuple(nu); R=len(lam)
    def go(state,lastrow,k,D):
        if state==lam: res[frozenset(D)]+=1; return
        for i in range(R):
            if state[i]<lam[i] and (i==0 or state[i-1]>state[i]):
                ns=list(state); ns[i]+=1
                nd=D+([k-1] if lastrow is not None and i>lastrow else [])
                go(tuple(ns),i,k+1,nd)
    go(start,None,1,[]); return res  # descents labelled 1..n-1
def connected_ribbon(lam,nu):
    cells={(i,j) for i in range(len(lam)) for j in range(nu[i],lam[i])}
    # 2x2 square?
    if any((i+1,j) in cells and (i,j+1) in cells and (i+1,j+1) in cells for (i,j) in cells): return False
    # connected (edge adjacency)
    st=[next(iter(cells))]; seen={st[0]}
    while st:
        i,j=st.pop()
        for c in ((i+1,j),(i-1,j),(i,j+1),(i,j-1)):
            if c in cells and c not in seen: seen.add(c); st.append(c)
    return len(seen)==len(cells)
R,C,NMAX=map(int,sys.argv[1:4])
stats=Counter(); bad=[]
for lam in partitions_in_box(R,C):
    for nu in partitions_in_box(R,C):
        if any(nu[i]>lam[i] for i in range(R)): continue
        n=sum(lam)-sum(nu)
        if n<2 or n>NMAX: continue
        if connected_ribbon(lam,nu): continue
        N=des_sets(lam,nu)
        # orbits of subsets of [n] (1..n) under rotation
        def rot(J): return frozenset((x % n)+1 for x in J)
        orb={}
        idx=0
        for m in range(1<<n):
            J=frozenset(i+1 for i in range(n) if m>>i&1)
            if J in orb: continue
            K=J
            while K not in orb: orb[K]=idx; K=rot(K)
            idx+=1
        rows=[];rhs=[]
        for m in range(1<<(n-1)):
            D=frozenset(i+1 for i in range(n-1) if m>>i&1)
            r=np.zeros(idx); r[orb[D]]+=1; r[orb[D|{n}]]+=1
            rows.append(r); rhs.append(N.get(D,0))
        A=np.array(rows); b=np.array(rhs,float)
        from scipy.optimize import milp, LinearConstraint, Bounds
        ub=np.full(idx,np.inf); ub[orb[frozenset()]]=0; ub[orb[frozenset(range(1,n+1))]]=0
        sol=milp(c=np.zeros(idx),constraints=LinearConstraint(A,b,b),integrality=np.ones(idx),bounds=Bounds(np.zeros(idx),ub))
        if sol.status!=0: stats['infeasible']+=1; continue
        g=sol.x
        # check uniqueness of fiber solution: maximize/minimize each? skip

        # force empty and full set orbits to 0 (non-Escher): check
        unique=all(not (g[orb[D]]>0.5 and g[orb[D|{n}]]>0.5) for D in map(lambda m: frozenset(i+1 for i in range(n-1) if m>>i&1), range(1<<(n-1))))
        dvals=sorted({len(D) for D in N})
        twoval = len(dvals)<=2
        okints=np.allclose(A@g,b) and np.allclose(g,np.round(g)) and (g>-1e-9).all()
        cells=[(i,j) for i in range(len(lam)) for j in range(nu[i],lam[i])]
        rows={i for i,j in cells}; cols={j for i,j in cells}
        isrect = len(cells)==len(rows)*len(cols) and max(rows)-min(rows)+1==len(rows) and max(cols)-min(cols)+1==len(cols)
        stats[(unique,twoval or isrect)]+=1
        if unique!=(twoval or isrect): bad.append((lam,nu,dvals))
print(stats); print(bad)
