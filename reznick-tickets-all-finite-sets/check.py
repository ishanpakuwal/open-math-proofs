"""Computes the tickets of the two-variable families of the write-up for ten sets A, for m = 1 to 15.
Ranks are taken modulo the prime 2^61 - 1. Independence modulo the prime implies independence
over the rationals; dependence at m in A is proved in the write-up."""
from fractions import Fraction as F
from math import comb
P=(1<<61)-1
def binom(a,j):
    r=F(1)
    for i in range(j): r=r*(a-i)/(i+1)
    return r
def mul(p,q):
    r={}
    for i,a in p.items():
        for j,b in q.items(): r[i+j]=(r.get(i+j,0)+a*b)%P
    return {k:v for k,v in r.items() if v}
def pw(p,m):
    r={0:1}
    for _ in range(m): r=mul(r,p)
    return r
def rank(rows):
    piv={}
    for r in rows:
        r=dict(r)
        while r:
            k=min(r)
            if k in piv:
                c=r[k]
                for i,v in piv[k].items():
                    x=(r.get(i,0)-c*v)%P
                    if x: r[i]=x
                    else: r.pop(i,None)
            else:
                iv=pow(r[k],-1,P); piv[k]={i:v*iv%P for i,v in r.items()}; break
    return len(piv)
def fam(A):
    d=1+sum(a*a for a in A); f=[{0:1},{d:1}]
    for n,a in enumerate(sorted(A),1):
        sh=(d+1)*n
        R={}
        for j in range(a+1):
            c=binom(F(1,a),j)*a**j
            c=c.numerator*pow(c.denominator,-1,P)%P
            if c: R[sh+a*j]=c
        f.append(R)
        f+=[{sh+s:1} for s in [0,1]+list(range(a+1,a*a+1))]
    return f
for A in [[],[1],[2],[1,2],[2,3],[1,4],[2,5],[1,3,5],[2,4,6],[3,7]]:
    f=fam(A); t=[m for m in range(1,16) if rank([pw(p,m) for p in f])<len(f)]
    print('A =',A,' forms:',len(f),' ticket up to 15:',t,' agrees:',t==A)
    assert t==A
