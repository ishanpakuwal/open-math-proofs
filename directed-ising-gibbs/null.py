"""Null space of the linear balance equations for directed Ising models at cosh 2K = 5/3.
For each lattice and each choice of half of the neighbours, prints the dimension of the space of
all rates w(spin, the chosen half) that leave the Gibbs measure stationary (numerical rank).
Expected: 1 for the chain, the square lattice and three of the four halves {a, b, a+b} type of the
triangular lattice; 0 for everything else."""
import itertools, numpy as np, sys
from fractions import Fraction as Fr
def nullspace(V,ch=Fr(5,3),sh=Fr(4,3)):   # cosh2K, sinh2K : 25/9-16/9=1
    m=len(V);O=tuple([0]*len(V[0]));neg=[tuple(-x for x in v) for v in V]
    plus=[O]+list(V)
    # w(s0,s+) = sum_S w_S prod; a(s0,s+) = w(-s0,s+) * prod_j (ch - s0 sj sh)   (Gibbs ratio over V), then times prod over -V
    subs=[frozenset(c) for r in range(m+2) for c in itertools.combinations(plus,r)]
    def mul(p,q):
        r={}
        for a,x in p.items():
            for b,y in q.items():
                k=a^b; r[k]=r.get(k,0)+x*y
        return r
    E={frozenset():Fr(1)}
    for v in list(V)+neg: E=mul(E,{frozenset():ch,frozenset([O,v]):-sh})
    def canon(S):
        if not S: return S
        c=min(S); return frozenset(tuple(x-y for x,y in zip(p,c)) for p in S)
    rows={};M=np.zeros((0,0));cols=[]
    for S in subs:
        sg=-1 if O in S else 1
        col={}
        for k,x in E.items():
            kk=canon(k^S); col[kk]=col.get(kk,0)+sg*x
        kk=canon(S); col[kk]=col.get(kk,0)-1
        cols.append(col)
        for k in col: rows.setdefault(k,len(rows))
    M=np.zeros((len(rows),len(cols)))
    for j,c in enumerate(cols):
        for k,x in c.items(): M[rows[k],j]=float(x)
    s=np.linalg.svd(M,compute_uv=True)
    r=(s[1]>1e-9*s[1][0]).sum(); return len(cols)-r, s[2][r:], subs
if __name__=="__main__":
    def halves(N):
        P=[]
        for v in N:
            if tuple(-x for x in v) not in P: P.append(v)
        return P
    u,a,b=(1,0,0),(0,1,0),(0,0,1); sub=lambda p,q:tuple(x-y for x,y in zip(p,q))
    L={'chain':[(1,)],'square':[(1,0),(0,1)],'triangular':[(1,0),(0,1),(1,1)],'triangular bad half':[(1,0),(0,1),(-1,-1)],
     'cubic':[(1,0,0),(0,1,0),(0,0,1)],
     'bcc':[(1,1,1),(1,-1,1),(1,1,-1),(1,-1,-1)],'hex layers z=8':[(1,0,0),(0,1,0),(1,1,0),(0,0,1)],
     'z=10':[u,a,sub(u,a),b,sub(u,b)]}
    for n,P in L.items():
        out={}
        for sg in itertools.product((1,-1),repeat=len(P)-1):
            V=[P[0]]+[tuple(s*x for x in v) for s,v in zip(sg,P[1:])]
            d=nullspace(V)[0]; out.setdefault(d,[]).append(V)
        print(n,2*len(P),{d:len(x) for d,x in out.items()},[x[0] for d,x in out.items() if d],flush=True)
