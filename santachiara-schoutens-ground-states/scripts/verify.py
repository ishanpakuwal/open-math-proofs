# Verify: (1) X1 operator = G Q1 G^-1 with w(C)=d!(-1)^{C(d,2)+start*d}; (2) psi in ker Q, Phi∘Q=0, Phi(psi)=-L(L-2), for all-ones Q.
import sys
from math import factorial
from fractions import Fraction
from m import configs, Qup, nup, ndn
from x1 import X1
from hs import configs_h
from mom import T
ONE={k:(lambda n,m:1) for k in X1}
def d(c):
    s,q=c[1],c[2]
    return (s-q)//2 if s%2 else s//2
def W(st):
    v=1
    for c in st:
        dd=d(c); v*=factorial(dd)*(-1)**(dd*(dd-1)//2+c[0]*dd)
    return v
def check_G(L):
    bad=0
    for s in configs(L):
        if sum(c[1] for c in s)>L-2: continue
        a=Qup(s,L,X1); b=Qup(s,L,ONE)
        for t in set(a)|set(b):
            if Fraction(a.get(t,0))!=Fraction(b.get(t,0)*W(t),W(s)): bad+=1
    return bad
def holes(s,L):
    occ=set()
    for c in s:
        for k in range(c[1]): occ.add((c[0]+k)%L)
    return sorted(set(range(L))-occ)
def s0val(s,L):
    # s has hole at L-1: blocks from site 0
    hl=holes(s,L); h1=hl[0]; a1=h1+1; a2=L-a1
    cl=[x for x in s if x[0]==0]
    q1=(cl[0][2] if (cl and a1>1) else 0)
    return {0:a1-a2,1:2*a2,-1:-2*a1}[q1], (1 if (a1==1 or a1==L-1) else 0)*(1 if a1==1 else -1)
def covariant(s,L,idx):
    # rotate s by T until a hole sits at L-1; Phi(T^r s)*sigma = (-1)^r Phi(s)
    r=0; sg=1; cur=s
    while L-1 not in holes(cur,L):
        cur,g=T(cur,L); sg*=g; r+=1
    v=s0val(cur,L)[idx]
    return v*(-1)**r*sg   # Phi(s) = (-1)^r sg Phi(T^r s)
def check_proof(L):
    n=L//2-1
    A=[s for s in configs_h(L,3) if (nup(s),ndn(s))==(n-1,n)]
    B=[s for s in configs_h(L,2) if (nup(s),ndn(s))==(n,n)]
    phi={s:covariant(s,L,0) for s in B}
    psi={s:covariant(s,L,1) for s in B}
    badA=sum(1 for a in A if sum(v*phi[t] for t,v in Qup(a,L,ONE).items())!=0)
    out={}
    for s,v in psi.items():
        for t,w in Qup(s,L,ONE).items(): out[t]=out.get(t,0)+v*w
    badC=sum(1 for v in out.values() if v)
    pair=sum(phi[s]*psi[s] for s in B)
    return badA,badC,pair,-L*(L-2)
for L in range(4,int(sys.argv[1])+1,2):
    print(L,'G-identity bad:',check_G(L) if L<=10 else '-', 'proof checks (badA,badC,pair,expected):',check_proof(L),flush=True)
